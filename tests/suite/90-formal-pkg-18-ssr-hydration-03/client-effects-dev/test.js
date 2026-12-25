import { defineTest } from '#harness';
import { runClient } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.client.not-hydrating"],
	description: "The effects of a hydrated instance and of its child run after hydrate returned, when hydration has finished, so their calls call fn for keys that the server transferred (hydrate only: needs the server output, whose script the test runs itself)",
	kind: 'runtime',
	modes: ['hydrate'],
	level: 'diagnostic',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: { hydrate: [] },
	test: (ctx) => runClient(ctx, [
			{"hydrate":[{"call":"k","fn":{"label":"f3242","value":"no"},"caught":true},{"define":"e","do":[{"call":"k","fn":{"label":"f3243","value":{"count":true}},"caught":true},{"call":"p","fn":{"label":"f3244","throws":"t"},"caught":true},{"call":"unknown","fn":{"label":"f3245","value":"u"},"caught":true}],"effect":true},{"child":[{"call":"n","fn":{"label":"f3246","value":"no"},"caught":true},{"define":"f","do":[{"call":"n","fn":{"label":"f3247","value":{"count":true}},"caught":true},{"call":"k","fn":{"label":"f3248","value":"child"},"caught":true}],"effect":true}]}],"found":true,"recover":true,"mismatch":false},
			{"invoke":"f","effects":"flush"},
			{"invoke":"e","effects":"done"},
			{"call":"k","fn":{"label":"f3249","value":"after the effects"},"caught":true}
		], [
			["value","k","server k"],
			["value","n",{"num":"1"}],
			["fn","f3247"],
			["value","n",{"num":"0"}],
			["fn","f3248"],
			["value","k","child"],
			["fn","f3243"],
			["value","k",{"num":"2"}],
			["fn","f3244"],
			["threw","p",{"user":"t"}],
			["fn","f3245"],
			["value","unknown","u"],
			["fn","f3249"],
			["value","k","after the effects"]
		])
});
