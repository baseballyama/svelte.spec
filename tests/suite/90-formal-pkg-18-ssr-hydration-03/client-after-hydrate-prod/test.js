import { defineTest } from '#harness';
import { runClient } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.client.not-hydrating","api.hydratable.client.transferred"],
	description: "During hydration the transferred values are returned; after hydrate returned, functions that the hydrated instance and its child created call fn, and so do later instances of mount (hydrate only: needs the server output, whose script the test runs itself)",
	kind: 'runtime',
	modes: ['hydrate'],
	level: 'diagnostic',
	compileOptions: { dev: false, experimental: { async: true } },
	runtimeWarnings: { hydrate: [] },
	test: (ctx) => runClient(ctx, [
			{"define":"h","do":[{"call":"k","fn":{"label":"f3193","value":"h"},"caught":true}]},
			{"hydrate":[{"call":"k","fn":{"label":"f3194","value":"no"},"caught":true},{"define":"g","do":[{"call":"k","fn":{"label":"f3195","value":{"count":true}},"caught":true},{"call":"p","fn":{"label":"f3196","value":"g"},"caught":true}]},{"invoke":"h"},{"child":[{"call":"p","fn":{"label":"f3197","value":"no"},"caught":true},{"define":"i","do":[{"call":"n","fn":{"label":"f3198","value":{"count":true}},"caught":true}]}]}],"found":true,"recover":true,"mismatch":false},
			{"invoke":"g"},
			{"invoke":"i"},
			{"invoke":"h"},
			{"mount":[{"call":"k","fn":{"label":"f3199","value":"mounted"},"caught":true},{"invoke":"g"},{"child":[]}]},
			{"hydrate":[{"invoke":"g"},{"child":[{"invoke":"i"}]}],"found":true,"recover":true,"mismatch":false},
			{"invoke":"g"}
		], [
			["value","k","server k"],
			["value","k","server k"],
			["value","p",{"obj":[["q",{"promise":"server p"}]]}],
			["fn","f3195"],
			["value","k",{"num":"0"}],
			["fn","f3196"],
			["value","p","g"],
			["fn","f3198"],
			["value","n",{"num":"2"}],
			["fn","f3193"],
			["value","k","h"],
			["fn","f3199"],
			["value","k","mounted"],
			["fn","f3195"],
			["value","k",{"num":"5"}],
			["fn","f3196"],
			["value","p","g"],
			["value","k","server k"],
			["value","p",{"obj":[["q",{"promise":"server p"}]]}],
			["value","n",{"num":"1"}],
			["fn","f3195"],
			["value","k",{"num":"7"}],
			["fn","f3196"],
			["value","p","g"]
		])
});
