import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.isolation","api.hydratable.server.value"],
	description: "Concurrent renders with the same keys: each call gets the value of its own render, each render calls its functions, and different values in different renders do not clobber",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: { server: [] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["fn","f59"],
			["value","k","A"],
			["fn","f63"],
			["value","k","B"],
			["fn","f66"],
			["value","l","C"],
			["fn","f67"],
			["value","k","C"],
			["fn","f60"],
			["value","k","A"],
			["fn","f64"],
			["value","k","B"],
			["fn","f65"],
			["value","l","B"],
			["fn","f61"],
			["value","l","A"],
			["fn","f62"],
			["value","l","A"],
			["fn","f68"],
			["value","k","C"]
		],
		renders: [
			{"at":20},
			{"at":15},
			{"at":38}
		],
		warnings: []
	})
});
