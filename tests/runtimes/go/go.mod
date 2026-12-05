module leanto.runtimes.host

go 1.23

require (
	cart.gen v0.0.0
	semver.gen v0.0.0
)

replace (
	cart.gen => ./gen/cart
	semver.gen => ./gen/semver
)
