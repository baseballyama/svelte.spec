import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.value","api.hydratable.server.context","api.hydratable.server.async-context","api.hydratable.server.isolation","api.hydratable.server.unresolved","api.hydratable.server.clobbering"],
	description: "A random program of concurrent renders in development mode: the order of the calls of functions, the outcome of every call of hydratable, the warnings, and how and when every render settles",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: { server: ["unresolved_hydratable","unresolved_hydratable"] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["fn","f562"],
			["value","m","v1"],
			["fn","f563"],
			["value","k",{"promise":true}],
			["fn","f564"],
			["value","l",{"arr":[{"num":"2"},"v1"]}],
			["fn","f565"],
			["value","m","v1"],
			["fn","f566"],
			["value","l",{"arr":[{"num":"2"},"v1"]}],
			["fn","f567"],
			["value","m","v1"],
			["fn","f568"],
			["value","m","v1"],
			["fn","f569"],
			["value","l",{"arr":[{"num":"2"},"v1"]}],
			["fn","f570"],
			["value","k",{"promise":true}],
			["fn","f571"],
			["threw","m",{"user":"t0"}],
			["fn","f572"],
			["value","k",{"promise":true}],
			["fn","f556"],
			["value","l",{"arr":[{"arr":["v0","v1"]},{"promise":true}]}],
			["fn","f557"],
			["threw","l",{"other":true}],
			["fn","f558"],
			["value","k","v1"],
			["fn","f559"],
			["value","l",{"arr":[{"arr":["v0","v1"]},{"promise":true}]}],
			["fn","f560"],
			["threw","m",{"user":"t1"}],
			["fn","f573"],
			["value","k",{"promise":true}],
			["fn","f561"],
			["value","m","v1"],
			["threw","l",{"code":"server_context_required"}],
			["threw","m",{"code":"server_context_required"}]
		],
		renders: [
			{"at":369906},
			{"error":{"code":"hydratable_clobbering"}},
			{"error":{"code":"hydratable_clobbering"}},
			{"at":3604629}
		],
		warnings: [[0,1],[325383,1]]
	})
});
