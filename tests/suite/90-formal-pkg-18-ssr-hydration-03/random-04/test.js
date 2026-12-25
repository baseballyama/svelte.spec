import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.context","api.hydratable.server.async-context","api.hydratable.server.isolation","api.hydratable.server.unresolved","api.hydratable.server.clobbering"],
	description: "A random program of concurrent renders in production mode: the order of the calls of functions, the outcome of every call of hydratable, the warnings, and how and when every render settles",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: false, experimental: { async: true } },
	runtimeWarnings: { server: ["unresolved_hydratable","unresolved_hydratable","unresolved_hydratable"] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["value","m","v1"],
			["threw","k",{"other":true}],
			["value","k","v0"],
			["value","l",{"promise":true}],
			["value","l",{"promise":true}],
			["value","m","v1"],
			["value","m","v1"],
			["threw","l",{"code":"server_context_required"}],
			["threw","m",{"code":"server_context_required"}],
			["value","k",{"promise":true}],
			["value","k",{"promise":true}],
			["value","l","v0"],
			["value","m","v1"],
			["value","k",{"promise":true}],
			["value","k",{"promise":true}],
			["value","m","v1"],
			["value","m","v0"],
			["value","l",{"promise":true}],
			["value","m","v1"],
			["value","l",{"promise":true}],
			["value","k","v0"],
			["value","l",{"promise":true}],
			["value","l",{"promise":true}],
			["value","m","v0"],
			["value","k","v0"],
			["value","m","v0"],
			["value","k","v0"],
			["value","m","v0"],
			["value","m","v0"],
			["value","k","v0"],
			["value","m","v0"],
			["value","k",{"promise":true}],
			["value","l",{"promise":true}],
			["value","l",{"promise":true}],
			["value","l",{"promise":true}],
			["value","l",{"promise":true}],
			["value","m","v1"],
			["value","k",{"promise":true}]
		],
		renders: [
			{"at":2318656},
			{"at":2325112},
			{"at":1553504}
		],
		warnings: [[1041248,1],[1765916,1],[2094343,1]]
	})
});
