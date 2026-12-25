import { defineTest } from '#harness';
import { runClient } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.client.not-hydrating"],
	description: "hydrate called by the script of an instance of mount: its instance is hydrating, and the calls after it call fn again (hydrate only: needs the server output, whose script the test runs itself)",
	kind: 'runtime',
	modes: ['hydrate'],
	level: 'diagnostic',
	compileOptions: { dev: false, experimental: { async: true } },
	runtimeWarnings: { hydrate: ["hydratable_missing_but_expected"] },
	test: (ctx) => runClient(ctx, [
			{"mount":[{"call":"k","fn":{"label":"f3219","value":"before"},"caught":true},{"hydrate":[{"call":"k","fn":{"label":"f3220","value":"no"},"caught":true},{"child":[{"call":"p","fn":{"label":"f3221","value":"no"},"caught":true}]}],"found":true,"recover":true,"mismatch":false},{"call":"k","fn":{"label":"f3222","value":"after"},"caught":true},{"child":[{"call":"n","fn":{"label":"f3223","value":{"count":true}},"caught":true}]}]},
			{"hydrate":[{"call":"unknown","fn":{"label":"f3224","value":"missing"},"caught":false},{"child":[]}],"found":true,"recover":true,"mismatch":false},
			{"call":"k","fn":{"label":"f3225","value":"after a missing key"},"caught":true}
		], [
			["fn","f3219"],
			["value","k","before"],
			["value","k","server k"],
			["value","p",{"obj":[["q",{"promise":"server p"}]]}],
			["fn","f3222"],
			["value","k","after"],
			["fn","f3223"],
			["value","n",{"num":"2"}],
			["fn","f3224"],
			["value","unknown","missing"],
			["fn","f3225"],
			["value","k","after a missing key"]
		])
});
