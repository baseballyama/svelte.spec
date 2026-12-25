import { defineTest } from '#harness';
import { runClient } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.client.not-hydrating"],
	description: "When hydration fails (a mismatch at the end of the root, an exception of a script), the instance that is mounted instead calls fn, although the same script received transferred values before; after a hydration that failed with or without recovery, calls call fn; so does an instance that hydrate mounts because there is no server output (hydrate only: needs the server output, whose script the test runs itself)",
	kind: 'runtime',
	modes: ['hydrate'],
	level: 'diagnostic',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: { hydrate: ["hydration_mismatch","hydration_mismatch"] },
	test: (ctx) => runClient(ctx, [
			{"hydrate":[{"call":"k","fn":{"label":"f3250","value":{"count":true}},"caught":true},{"child":[{"call":"p","fn":{"label":"f3251","value":"recovered"},"caught":true}]}],"found":true,"recover":true,"mismatch":true},
			{"call":"k","fn":{"label":"f3252","value":"after recovery"},"caught":true},
			{"attempt":[{"hydrate":[{"call":"k","fn":{"label":"f3253","value":"not reached"},"caught":true},{"child":[]}],"found":true,"recover":false,"mismatch":true}]},
			{"call":"k","fn":{"label":"f3254","value":"after hydration_failed"},"caught":true},
			{"attempt":[{"hydrate":[{"call":"k","fn":{"label":"f3255","value":{"count":true}},"caught":true},{"throw":"user"},{"child":[]}],"found":true,"recover":true,"mismatch":false}]},
			{"call":"k","fn":{"label":"f3256","value":"after the recovery threw"},"caught":true},
			{"hydrate":[{"call":"k","fn":{"label":"f3257","value":"no server output"},"caught":true},{"child":[{"call":"n","fn":{"label":"f3258","value":{"count":true}},"caught":true}]}],"found":false,"recover":true,"mismatch":false},
			{"attempt":[{"hydrate":[{"call":"k","fn":{"label":"f3259","value":"never"},"caught":true},{"child":[]}],"found":false,"recover":false,"mismatch":false}]},
			{"call":"n","fn":{"label":"f3260","value":"end"},"caught":true}
		], [
			["value","k","server k"],
			["value","p",{"obj":[["q",{"promise":"server p"}]]}],
			["fn","f3250"],
			["value","k",{"num":"0"}],
			["fn","f3251"],
			["value","p","recovered"],
			["fn","f3252"],
			["value","k","after recovery"],
			["value","k","server k"],
			["fn","f3254"],
			["value","k","after hydration_failed"],
			["value","k","server k"],
			["fn","f3255"],
			["value","k",{"num":"4"}],
			["fn","f3256"],
			["value","k","after the recovery threw"],
			["fn","f3257"],
			["value","k","no server output"],
			["fn","f3258"],
			["value","n",{"num":"7"}],
			["fn","f3260"],
			["value","n","end"]
		])
});
