import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.unresolved"],
	description: "unresolved_hydratable is emitted once for each promise in a hydratable value that has not settled when the content has been produced; the render settles when the last promise has",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: false, experimental: { async: true } },
	runtimeWarnings: { server: ["unresolved_hydratable","unresolved_hydratable","unresolved_hydratable","unresolved_hydratable","unresolved_hydratable","unresolved_hydratable","unresolved_hydratable","unresolved_hydratable","unresolved_hydratable"] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["fn","f76"],
			["value","a",{"promise":true}],
			["fn","f77"],
			["value","a",{"promise":true}],
			["fn","f78"],
			["value","a",{"arr":[{"promise":true},{"promise":true},{"obj":[["p",{"promise":true}]]}]}],
			["fn","f79"],
			["value","a",{"promise":true}],
			["fn","f80"],
			["value","a",{"promise":true}],
			["fn","f81"],
			["value","a",{"map":[["m",{"promise":true}]]}],
			["fn","f82"],
			["value","b",{"set":[{"promise":true},{"promise":true}]}],
			["fn","f84"],
			["value","a",{"promise":true}],
			["fn","f85"],
			["value","a",{"promise":true}],
			["fn","f83"],
			["value","a",{"promise":true}]
		],
		renders: [
			{"at":5},
			{"at":1007},
			{"at":40},
			{"at":60},
			{"at":80},
			{"at":26},
			{"at":92},
			{"error":{"code":"hydratable_serialization_failed"}},
			{"error":{"user":"no content"}}
		],
		warnings: [[5,1],[10,6],[11,2]]
	})
});
