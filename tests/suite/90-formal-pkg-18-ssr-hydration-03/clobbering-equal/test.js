import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.clobbering","api.hydratable.server.clobbering-equal"],
	description: "In development mode, later calls whose values serialize identically do not make the render fail, whenever their promises settle; the render waits for the promises of both",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: { server: [] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["fn","f128"],
			["value","k","a"],
			["fn","f129"],
			["value","k","a"],
			["fn","f130"],
			["value","k",{"num":"-0"}],
			["fn","f131"],
			["value","k",{"num":"-0"}],
			["fn","f132"],
			["value","k",{"num":"NaN"}],
			["fn","f133"],
			["value","k",{"num":"NaN"}],
			["fn","f134"],
			["value","k",{"undefined":true}],
			["fn","f135"],
			["value","k",{"undefined":true}],
			["fn","f136"],
			["value","k",{"obj":[["a",{"arr":[null,{"bool":false}]}]]}],
			["fn","f137"],
			["value","k",{"obj":[["a",{"arr":[null,{"bool":false}]}]]}],
			["fn","f138"],
			["value","k",{"promise":true}],
			["fn","f139"],
			["value","k",{"promise":true}],
			["fn","f140"],
			["value","k",{"arr":[{"promise":true},{"promise":true}]}],
			["fn","f141"],
			["value","k",{"arr":[{"promise":true},{"promise":true}]}],
			["fn","f142"],
			["value","k",{"promise":true}],
			["fn","f143"],
			["value","k",{"promise":true}],
			["fn","f144"],
			["value","k",{"map":[["a",{"promise":true}]]}],
			["fn","f145"],
			["value","k",{"map":[["a",{"promise":true}]]}]
		],
		renders: [
			{"at":100},
			{"at":100},
			{"at":100},
			{"at":100},
			{"at":100},
			{"at":100},
			{"at":100},
			{"at":100},
			{"at":100}
		],
		warnings: []
	})
});
