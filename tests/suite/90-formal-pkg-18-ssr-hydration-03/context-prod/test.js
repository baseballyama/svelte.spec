import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.context","api.hydratable.server.async-context"],
	description: "hydratable throws server_context_required without calling fn outside of any render, in a synchronous render and its children, after an await and in a reaction outside of renders, and in a function that a render created when code outside the render calls it, also while the render is suspended; the same function called by the render works",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: false, experimental: { async: true } },
	runtimeWarnings: { server: [] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["threw","a",{"code":"server_context_required"}],
			["threw","b",{"code":"server_context_required"}],
			["threw","c",{"code":"server_context_required"}],
			["threw","e",{"code":"server_context_required"}],
			["fn","f15"],
			["value","d","x"],
			["threw","f",{"code":"server_context_required"}],
			["threw","i",{"code":"server_context_required"}],
			["threw","g",{"code":"server_context_required"}],
			["threw","g",{"code":"server_context_required"}],
			["fn","f14"],
			["value","g","from g"],
			["threw","h",{"code":"server_context_required"}],
			["threw","l",{"code":"server_context_required"}],
			["fn","f16"],
			["value","h","from h"]
		],
		renders: [
			{"at":20},
			{"at":20}
		],
		warnings: []
	})
});
