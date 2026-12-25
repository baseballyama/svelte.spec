import { defineTest } from '#harness';
import { runClient } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.client.not-hydrating"],
	description: "When hydration fails (a mismatch at the end of the root, an exception of a script), the instance that is mounted instead calls fn, although the same script received transferred values before; after a hydration that failed with or without recovery, calls call fn; so does an instance that hydrate mounts because there is no server output (hydrate only: needs the server output, whose script the test runs itself)",
	kind: 'runtime',
	modes: ['hydrate'],
	level: 'diagnostic',
	compileOptions: { dev: false, experimental: { async: true } },
	runtimeWarnings: { hydrate: ["hydration_mismatch","hydration_mismatch"] },
	test: (ctx) => runClient(ctx, [
			{"hydrate":[{"call":"k","fn":{"label":"f3208","value":{"count":true}},"caught":true},{"child":[{"call":"p","fn":{"label":"f3209","value":"recovered"},"caught":true}]}],"found":true,"recover":true,"mismatch":true},
			{"call":"k","fn":{"label":"f3210","value":"after recovery"},"caught":true},
			{"attempt":[{"hydrate":[{"call":"k","fn":{"label":"f3211","value":"not reached"},"caught":true},{"child":[]}],"found":true,"recover":false,"mismatch":true}]},
			{"call":"k","fn":{"label":"f3212","value":"after hydration_failed"},"caught":true},
			{"attempt":[{"hydrate":[{"call":"k","fn":{"label":"f3213","value":{"count":true}},"caught":true},{"throw":"user"},{"child":[]}],"found":true,"recover":true,"mismatch":false}]},
			{"call":"k","fn":{"label":"f3214","value":"after the recovery threw"},"caught":true},
			{"hydrate":[{"call":"k","fn":{"label":"f3215","value":"no server output"},"caught":true},{"child":[{"call":"n","fn":{"label":"f3216","value":{"count":true}},"caught":true}]}],"found":false,"recover":true,"mismatch":false},
			{"attempt":[{"hydrate":[{"call":"k","fn":{"label":"f3217","value":"never"},"caught":true},{"child":[]}],"found":false,"recover":false,"mismatch":false}]},
			{"call":"n","fn":{"label":"f3218","value":"end"},"caught":true}
		], [
			["value","k","server k"],
			["value","p",{"obj":[["q",{"promise":"server p"}]]}],
			["fn","f3208"],
			["value","k",{"num":"0"}],
			["fn","f3209"],
			["value","p","recovered"],
			["fn","f3210"],
			["value","k","after recovery"],
			["value","k","server k"],
			["fn","f3212"],
			["value","k","after hydration_failed"],
			["value","k","server k"],
			["fn","f3213"],
			["value","k",{"num":"4"}],
			["fn","f3214"],
			["value","k","after the recovery threw"],
			["fn","f3215"],
			["value","k","no server output"],
			["fn","f3216"],
			["value","n",{"num":"7"}],
			["fn","f3218"],
			["value","n","end"]
		])
});
