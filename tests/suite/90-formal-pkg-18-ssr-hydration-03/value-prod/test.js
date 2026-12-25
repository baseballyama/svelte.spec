import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.value"],
	description: "A call with a key that has no entry calls fn once and returns its result; calls whose fn throws, or returns a value that is not serializable, add no entry, so the next call with the key calls its fn; the values are the number of functions called before",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: false, experimental: { async: true } },
	runtimeWarnings: { server: [] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["fn","f1"],
			["threw","k",{"user":"no"}],
			["fn","f2"],
			["threw","k",{"other":true}],
			["fn","f3"],
			["threw","k",{"other":true}],
			["fn","f4"],
			["threw","k",{"user":"again"}],
			["fn","f5"],
			["threw","k",{"user":"later"}],
			["fn","f6"],
			["value","k",{"num":"5"}],
			["fn","f7"],
			["value","other",{"obj":[["n",{"num":"6"}],["p",{"promise":true}]]}],
			["fn","f8"],
			["value","third",{"num":"7"}],
			["fn","f9"],
			["threw","child",{"user":"c"}],
			["fn","f10"],
			["value","child",{"num":"9"}]
		],
		renders: [
			{"at":16}
		],
		warnings: []
	})
});
