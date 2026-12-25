import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.value","api.hydratable.server.context","api.hydratable.server.async-context","api.hydratable.server.isolation","api.hydratable.server.unresolved","api.hydratable.server.clobbering"],
	description: "A random program of concurrent renders in development mode: the order of the calls of functions, the outcome of every call of hydratable, the warnings, and how and when every render settles",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: { server: [] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["fn","f3061"],
			["threw","m",{"other":true}],
			["threw","m",{"code":"server_context_required"}],
			["threw","k",{"code":"server_context_required"}],
			["fn","f3091"],
			["value","k",{"num":"1"}]
		],
		renders: [
			{"error":{"other":true}},
			{"at":1075230},
			{"at":1587194}
		],
		warnings: []
	})
});
