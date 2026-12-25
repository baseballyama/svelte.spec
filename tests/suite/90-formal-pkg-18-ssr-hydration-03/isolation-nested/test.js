import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.isolation","api.hydratable.server.async-context"],
	description: "A render started by the instance script of another one has its own table, also for a function that the outer render created; a clobbered inner render does not fail the outer one, and an unresolved promise warns once",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: { server: ["unresolved_hydratable"] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["fn","f69"],
			["value","k","outer"],
			["fn","f71"],
			["value","k","inner"],
			["fn","f70"],
			["value","g",{"num":"2"}],
			["fn","f74"],
			["value","k","outer"],
			["fn","f70"],
			["value","g",{"num":"4"}],
			["fn","f72"],
			["value","k","inner"],
			["fn","f73"],
			["value","late",{"promise":true}],
			["fn","f75"],
			["value","late","mine"]
		],
		renders: [
			{"at":10},
			{"error":{"code":"hydratable_clobbering"}}
		],
		warnings: [[3,1]]
	})
});
