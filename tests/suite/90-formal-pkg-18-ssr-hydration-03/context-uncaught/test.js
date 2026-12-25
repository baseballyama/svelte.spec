import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.context"],
	description: "server_context_required is thrown to the caller: a synchronous render that does not catch it fails, and the code after the call does not run",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: false, experimental: { async: true } },
	runtimeWarnings: { server: [] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["threw","a",{"code":"server_context_required"}],
			["threw","g",{"code":"server_context_required"}],
			["fn","f41"],
			["value","g","x"],
			["fn","f42"],
			["value","after","x"]
		],
		renders: [
			{"at":0}
		],
		warnings: []
	})
});
