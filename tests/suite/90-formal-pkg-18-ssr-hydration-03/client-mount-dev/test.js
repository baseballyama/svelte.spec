import { defineTest } from '#harness';
import { runClient } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.client.not-hydrating"],
	description: "Instances of mount and their children call fn for keys that the server transferred, once for each call; so does code outside of components (hydrate only: needs the server output, whose script the test runs itself)",
	kind: 'runtime',
	modes: ['hydrate'],
	level: 'diagnostic',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: { hydrate: [] },
	test: (ctx) => runClient(ctx, [
			{"call":"k","fn":{"label":"f3226","value":"outside"},"caught":true},
			{"mount":[{"call":"k","fn":{"label":"f3227","value":{"count":true}},"caught":true},{"call":"k","fn":{"label":"f3228","value":{"count":true}},"caught":true},{"call":"p","fn":{"label":"f3229","throws":"t"},"caught":true},{"call":"unknown","fn":{"label":"f3230","value":"u"},"caught":true},{"child":[{"call":"p","fn":{"label":"f3231","value":"child"},"caught":true},{"call":"n","fn":{"label":"f3232","value":{"count":true}},"caught":true}]}]},
			{"attempt":[{"mount":[{"call":"k","fn":{"label":"f3233","throws":"stops"},"caught":false}]}]},
			{"call":"n","fn":{"label":"f3234","value":{"count":true}},"caught":true}
		], [
			["fn","f3226"],
			["value","k","outside"],
			["fn","f3227"],
			["value","k",{"num":"1"}],
			["fn","f3228"],
			["value","k",{"num":"2"}],
			["fn","f3229"],
			["threw","p",{"user":"t"}],
			["fn","f3230"],
			["value","unknown","u"],
			["fn","f3231"],
			["value","p","child"],
			["fn","f3232"],
			["value","n",{"num":"6"}],
			["fn","f3233"],
			["threw","k",{"user":"stops"}],
			["fn","f3234"],
			["value","n",{"num":"8"}]
		])
});
