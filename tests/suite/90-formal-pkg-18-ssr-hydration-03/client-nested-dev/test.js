import { defineTest } from '#harness';
import { runClient } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.client.not-hydrating"],
	description: "hydrate called by the script of an instance of mount: its instance is hydrating, and the calls after it call fn again (hydrate only: needs the server output, whose script the test runs itself)",
	kind: 'runtime',
	modes: ['hydrate'],
	level: 'diagnostic',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: { hydrate: [] },
	test: (ctx) => runClient(ctx, [
			{"mount":[{"call":"k","fn":{"label":"f3261","value":"before"},"caught":true},{"hydrate":[{"call":"k","fn":{"label":"f3262","value":"no"},"caught":true},{"child":[{"call":"p","fn":{"label":"f3263","value":"no"},"caught":true}]}],"found":true,"recover":true,"mismatch":false},{"call":"k","fn":{"label":"f3264","value":"after"},"caught":true},{"child":[{"call":"n","fn":{"label":"f3265","value":{"count":true}},"caught":true}]}]},
			{"attempt":[{"hydrate":[{"call":"unknown","fn":{"label":"f3266","value":"no"},"caught":false},{"child":[]}],"found":true,"recover":true,"mismatch":false}]},
			{"call":"k","fn":{"label":"f3267","value":"after a missing key"},"caught":true}
		], [
			["fn","f3261"],
			["value","k","before"],
			["value","k","server k"],
			["value","p",{"obj":[["q",{"promise":"server p"}]]}],
			["fn","f3264"],
			["value","k","after"],
			["fn","f3265"],
			["value","n",{"num":"2"}],
			["threw","unknown",{"code":"hydratable_missing_but_required"}],
			["fn","f3267"],
			["value","k","after a missing key"]
		])
});
