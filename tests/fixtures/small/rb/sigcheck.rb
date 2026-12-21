# frozen_string_literal: true

# The signatures (sig/*.rbs) against the generated Ruby they describe, both ways: ruby sigcheck.rb <dir>.
#
# <dir> has the .rb files (all of them are loaded) and sig/ with the .rbs. `rbs validate` (the caller's job)
# says the signatures are well formed; this says they are about this code. Of every class and module that
# the signatures declare: it exists, has the superclass and includes that they say; each method they give
# (instance, `self.`, attribute readers, `initialize`) exists and takes the arguments they say (how many
# required, how many optional, a rest, the keywords); each constant exists. And the other way: each public
# method, class, module and constant that the Ruby defines in them is in the signatures.
require "rbs"
require "pathname"

dir = File.expand_path(ARGV.fetch(0))
sigdir = File.join(dir, "sig")
Dir["#{dir}/**/*.rb"].sort.each { |f| require f }

loader = RBS::EnvironmentLoader.new
loader.add(path: Pathname(sigdir))
env = RBS::Environment.from_loader(loader).resolve_type_names
builder = RBS::DefinitionBuilder.new(env: env)

ours = ->(decl) { decl.location.buffer.name.to_s.start_with?(sigdir) }
problems = []
bad = ->(msg) { problems << msg }
checked = Hash.new(0)

# The arguments a method takes, as the numbers that its signature gives too.
shape_of_ruby = lambda do |params|
  [params.count { |t, _| t == :req }, params.count { |t, _| t == :opt }, params.any? { |t, _| t == :rest },
   params.select { |t, _| t == :keyreq }.map(&:last).sort, params.select { |t, _| t == :key }.map(&:last).sort]
end
shape_of_rbs = lambda do |fn|
  fn = fn.type
  # a signature that takes `untyped` arguments as a whole (`(?) -> T`) has no shape to compare
  return nil unless fn.is_a?(RBS::Types::Function)

  [fn.required_positionals.size, fn.optional_positionals.size, !fn.rest_positionals.nil?,
   fn.required_keywords.keys.sort, fn.optional_keywords.keys.sort]
end

compare = lambda do |what, ruby_method, defn|
  want = shape_of_ruby.(ruby_method.parameters)
  shapes = defn.method_types.filter_map { |t| shape_of_rbs.(t) }
  # a method with a block that it yields to has no block parameter in Ruby; blocks are not compared
  if shapes.none? { |s| s == want }
    bad.("#{what}: Ruby takes (req #{want[0]}, opt #{want[1]}, rest #{want[2]}, keyreq #{want[3]}, key #{want[4]}), RBS says " \
         "#{shapes.map { |s| "(req #{s[0]}, opt #{s[1]}, rest #{s[2]}, keyreq #{s[3]}, key #{s[4]})" }.join(" or ")}")
  end
  checked[:methods] += 1
end

declared = env.class_decls.select { |_, e| e.decls.any? { |d| ours.(d.decl) } }.keys
declared.each do |name|
  full = name.to_s.delete_prefix("::")
  begin
    mod = Object.const_get(full)
  rescue NameError
    bad.("#{full}: in the signatures, not in the Ruby")
    next
  end
  checked[:types] += 1
  decl = env.class_decls[name].decls.find { |d| ours.(d.decl) }.decl
  if decl.is_a?(RBS::AST::Declarations::Class)
    sup = decl.super_class&.name&.to_s&.delete_prefix("::") || "Object"
    bad.("#{full}: superclass is #{mod.superclass}, RBS says #{sup}") unless mod.is_a?(Class) && mod.superclass.name == sup
  end
  env.class_decls[name].decls.each do |d|
    d.decl.members.each do |m|
      next unless m.is_a?(RBS::AST::Members::Include)

      inc = Object.const_get(m.name.to_s.delete_prefix("::"))
      bad.("#{full}: does not include #{inc}") unless mod.include?(inc)
    end
  end

  # instance methods, and what the Ruby defines that they leave out
  inst = builder.build_instance(name).methods.select { |_, d| d.defined_in == name }
  inst.each do |m, defn|
    if m == :initialize
      um = mod.instance_method(:initialize)
      um.owner == mod ? compare.("#{full}#initialize", um, defn) : bad.("#{full}#initialize: RBS has one, the Ruby inherits it")
    elsif mod.public_method_defined?(m, false)
      compare.("#{full}##{m}", mod.public_instance_method(m), defn)
    else
      bad.("#{full}##{m}: in the signatures, not public in the Ruby")
    end
  end
  mod.public_instance_methods(false).each { |m| bad.("#{full}##{m}: public in the Ruby, not in the signatures") unless inst.key?(m) }
  if mod.is_a?(Class) && mod.instance_method(:initialize).owner == mod && !inst.key?(:initialize)
    bad.("#{full}#initialize: defined in the Ruby, not in the signatures")
  end

  # singleton methods
  sing = builder.build_singleton(name).methods.select { |_, d| d.defined_in == name }
  sing.each do |m, defn|
    next if m == :new && mod.is_a?(Class) # made from `initialize`

    if mod.singleton_class.public_method_defined?(m, false)
      compare.("#{full}.#{m}", mod.singleton_class.public_instance_method(m), defn)
    else
      bad.("#{full}.#{m}: in the signatures, not public in the Ruby")
    end
  end
  mod.singleton_class.public_instance_methods(false).each { |m| bad.("#{full}.#{m}: public in the Ruby, not in the signatures") unless sing.key?(m) }

  # constants: what the signatures declare is there, and each class or module the Ruby makes here is declared
  env.constant_decls.each do |cn, ce|
    next unless ours.(ce.decl) && cn.namespace.to_s == "#{name}::"

    checked[:constants] += 1
    bad.("#{cn}: in the signatures, not in the Ruby") unless mod.const_defined?(cn.name, false)
  end
  mod.constants(false).each do |c|
    v = mod.const_get(c)
    next unless v.is_a?(Module) && v.name == "#{full}::#{c}"

    bad.("#{v.name}: in the Ruby, not in the signatures") unless declared.any? { |n| n.to_s.delete_prefix("::") == v.name }
  end
end

puts "sigcheck #{dir}: #{checked[:types]} classes and modules, #{checked[:methods]} methods, #{checked[:constants]} constants"
unless problems.empty?
  puts problems.first(30)
  puts "... #{problems.length} in all" if problems.length > 30
  exit 1
end
