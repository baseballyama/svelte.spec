import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.clobbering"],
	description: "In production mode, different values for the same key do not make the render fail; calls return the first value (whether fn is called again is implementation-defined and not checked)",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: false, experimental: { async: true } },
	runtimeWarnings: { server: [] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["fn","f169"],
			["value","k","a"],
			["value","k","a"],
			["fn","f170"],
			["value","k",{"promise":true}],
			["value","k",{"promise":true}]
		],
		renders: [
			{"at":100},
			{"at":100}
		],
		warnings: []
	})
});
