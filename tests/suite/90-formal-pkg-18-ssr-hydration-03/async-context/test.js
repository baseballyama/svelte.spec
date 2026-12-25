import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.async-context"],
	description: "Calls after an await in an instance script, in child components created after asynchronous work and after their own awaits, in work that nothing awaits, in promise reactions and in a synchronous render started by the render use the table of the render: a second call with a key returns the first value",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: { server: [] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["fn","f46"],
			["value","a","first a"],
			["fn","f47"],
			["value","a","first a"],
			["fn","f48"],
			["value","b","first b"],
			["fn","f49"],
			["value","c","first c"],
			["fn","f52"],
			["value","b","first b"],
			["fn","f50"],
			["value","b","first b"],
			["fn","f51"],
			["value","c","first c"],
			["fn","f53"],
			["value","d","first d"],
			["fn","f54"],
			["value","a","first a"],
			["fn","f58"],
			["value","b","first b"],
			["fn","f55"],
			["value","e","first e"],
			["fn","f56"],
			["value","d","first d"],
			["fn","f57"],
			["value","e","first e"]
		],
		renders: [
			{"at":38}
		],
		warnings: []
	})
});
