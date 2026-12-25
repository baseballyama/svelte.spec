import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.context","api.hydratable.server.async-context","api.hydratable.server.isolation","api.hydratable.server.unresolved","api.hydratable.server.clobbering"],
	description: "A random program of concurrent renders in production mode: the order of the calls of functions, the outcome of every call of hydratable, the warnings, and how and when every render settles",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: false, experimental: { async: true } },
	runtimeWarnings: { server: [] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["value","m","v0"],
			["value","m","v1"],
			["value","l","v0"],
			["value","m","v1"],
			["value","m","v1"],
			["value","m","v1"],
			["value","l","v0"],
			["value","m","v1"],
			["value","m","v1"],
			["value","m","v1"],
			["value","k","v1"],
			["value","k","v1"],
			["value","m","v1"],
			["value","k","v1"],
			["value","k","v1"],
			["value","k","v1"],
			["value","k",{"obj":[["a","v0"]]}],
			["value","l","v0"],
			["value","l","v0"],
			["threw","m",{"user":"t1"}]
		],
		renders: [
			{"at":1282249},
			{"at":732103},
			{"at":711810}
		],
		warnings: []
	})
});
