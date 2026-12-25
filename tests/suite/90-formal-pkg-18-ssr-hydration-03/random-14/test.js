import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.value","api.hydratable.server.context","api.hydratable.server.async-context","api.hydratable.server.isolation","api.hydratable.server.unresolved","api.hydratable.server.clobbering"],
	description: "A random program of concurrent renders in development mode: the order of the calls of functions, the outcome of every call of hydratable, the warnings, and how and when every render settles",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: { server: ["unresolved_hydratable"] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["fn","f2951"],
			["threw","m",{"user":"t0"}],
			["fn","f2952"],
			["value","l",{"promise":true}],
			["threw","k",{"code":"server_context_required"}],
			["threw","k",{"code":"server_context_required"}],
			["fn","f2961"],
			["value","m","v0"],
			["fn","f2962"],
			["threw","m",{"user":"t1"}],
			["fn","f2963"],
			["threw","l",{"user":"t1"}],
			["fn","f2964"],
			["value","m","v0"],
			["threw","m",{"code":"server_context_required"}],
			["threw","m",{"code":"server_context_required"}],
			["threw","l",{"code":"server_context_required"}],
			["fn","f2953"],
			["value","k","v0"],
			["fn","f2954"],
			["threw","k",{"user":"t0"}],
			["fn","f2956"],
			["threw","k",{"user":"t2"}],
			["fn","f2957"],
			["value","k","v0"],
			["fn","f2958"],
			["value","k","v0"],
			["fn","f2959"],
			["value","m",{"promise":true}],
			["fn","f2960"],
			["value","m",{"promise":true}],
			["fn","f2955"],
			["value","m",{"promise":true}]
		],
		renders: [
			{"at":500716},
			{"error":{"code":"hydratable_clobbering"}},
			{"error":{"code":"hydratable_clobbering"}}
		],
		warnings: [[0,1]]
	})
});
