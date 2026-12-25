import { defineTest } from '#harness';
import { runServer } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.value","api.hydratable.server.context","api.hydratable.server.async-context","api.hydratable.server.isolation","api.hydratable.server.unresolved","api.hydratable.server.clobbering"],
	description: "A random program of concurrent renders in development mode: the order of the calls of functions, the outcome of every call of hydratable, the warnings, and how and when every render settles",
	kind: 'runtime',
	modes: ['server'],
	level: 'diagnostic',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: { server: ["unresolved_hydratable"] },
	testServer: (ctx) => runServer(ctx, {
		log: [
			["fn","f1797"],
			["value","m",{"arr":[{"promise":true},{"num":"1"}]}],
			["fn","f1798"],
			["value","l","v1"],
			["fn","f1799"],
			["threw","k",{"user":"t1"}],
			["threw","m",{"code":"server_context_required"}],
			["fn","f1811"],
			["value","k","v0"],
			["fn","f1812"],
			["threw","m",{"user":"t0"}],
			["fn","f1800"],
			["value","k",{"arr":[{"num":"5"},{"num":"5"}]}],
			["fn","f1801"],
			["value","l",{"obj":[["a","v1"]]}],
			["fn","f1802"],
			["value","m","v0"],
			["fn","f1803"],
			["value","k",{"arr":[{"num":"5"},{"num":"5"}]}],
			["fn","f1804"],
			["value","m","v0"],
			["fn","f1805"],
			["value","m","v0"],
			["fn","f1806"],
			["value","k",{"arr":[{"num":"5"},{"num":"5"}]}],
			["fn","f1807"],
			["value","m","v0"],
			["fn","f1808"],
			["threw","k",{"user":"t0"}],
			["fn","f1809"],
			["value","l",{"obj":[["a","v1"]]}],
			["fn","f1810"],
			["value","m","v0"],
			["threw","m",{"code":"server_context_required"}]
		],
		renders: [
			{"at":84774},
			{"error":{"code":"hydratable_clobbering"}},
			{"at":567856}
		],
		warnings: [[0,1]]
	})
});
