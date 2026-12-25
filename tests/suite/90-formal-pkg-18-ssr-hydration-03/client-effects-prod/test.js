import { defineTest } from '#harness';
import { runClient } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.client.not-hydrating"],
	description: "The effects of a hydrated instance and of its child run after hydrate returned, when hydration has finished, so their calls call fn for keys that the server transferred (hydrate only: needs the server output, whose script the test runs itself)",
	kind: 'runtime',
	modes: ['hydrate'],
	level: 'diagnostic',
	compileOptions: { dev: false, experimental: { async: true } },
	runtimeWarnings: { hydrate: [] },
	test: (ctx) => runClient(ctx, [
			{"hydrate":[{"call":"k","fn":{"label":"f3200","value":"no"},"caught":true},{"define":"e","do":[{"call":"k","fn":{"label":"f3201","value":{"count":true}},"caught":true},{"call":"p","fn":{"label":"f3202","throws":"t"},"caught":true},{"call":"unknown","fn":{"label":"f3203","value":"u"},"caught":true}],"effect":true},{"child":[{"call":"n","fn":{"label":"f3204","value":"no"},"caught":true},{"define":"f","do":[{"call":"n","fn":{"label":"f3205","value":{"count":true}},"caught":true},{"call":"k","fn":{"label":"f3206","value":"child"},"caught":true}],"effect":true}]}],"found":true,"recover":true,"mismatch":false},
			{"invoke":"f","effects":"flush"},
			{"invoke":"e","effects":"done"},
			{"call":"k","fn":{"label":"f3207","value":"after the effects"},"caught":true}
		], [
			["value","k","server k"],
			["value","n",{"num":"1"}],
			["fn","f3205"],
			["value","n",{"num":"0"}],
			["fn","f3206"],
			["value","k","child"],
			["fn","f3201"],
			["value","k",{"num":"2"}],
			["fn","f3202"],
			["threw","p",{"user":"t"}],
			["fn","f3203"],
			["value","unknown","u"],
			["fn","f3207"],
			["value","k","after the effects"]
		])
});
