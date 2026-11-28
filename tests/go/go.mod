module leanto.test

go 1.23

require (
	leanto.edge v0.0.0
	leanto.gen v0.0.0
)

replace (
	leanto.edge => ./edge/gen
	leanto.gen => ./gen
)
