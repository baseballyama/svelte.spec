import { defineTest } from '#harness';
import { runClient } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.client.not-hydrating"],
	description: "Instances of mount and their children call fn for keys that the server transferred, once for each call; so does code outside of components (hydrate only: needs the server output, whose script the test runs itself)",
	kind: 'runtime',
	modes: ['hydrate'],
	level: 'diagnostic',
	compileOptions: { dev: false, experimental: { async: true } },
	runtimeWarnings: { hydrate: [] },
	test: (ctx) => runClient(ctx, [
			{"call":"k","fn":{"label":"f3184","value":"outside"},"caught":true},
			{"mount":[{"call":"k","fn":{"label":"f3185","value":{"count":true}},"caught":true},{"call":"k","fn":{"label":"f3186","value":{"count":true}},"caught":true},{"call":"p","fn":{"label":"f3187","throws":"t"},"caught":true},{"call":"unknown","fn":{"label":"f3188","value":"u"},"caught":true},{"child":[{"call":"p","fn":{"label":"f3189","value":"child"},"caught":true},{"call":"n","fn":{"label":"f3190","value":{"count":true}},"caught":true}]}]},
			{"attempt":[{"mount":[{"call":"k","fn":{"label":"f3191","throws":"stops"},"caught":false}]}]},
			{"call":"n","fn":{"label":"f3192","value":{"count":true}},"caught":true}
		], [
			["fn","f3184"],
			["value","k","outside"],
			["fn","f3185"],
			["value","k",{"num":"1"}],
			["fn","f3186"],
			["value","k",{"num":"2"}],
			["fn","f3187"],
			["threw","p",{"user":"t"}],
			["fn","f3188"],
			["value","unknown","u"],
			["fn","f3189"],
			["value","p","child"],
			["fn","f3190"],
			["value","n",{"num":"6"}],
			["fn","f3191"],
			["threw","k",{"user":"stops"}],
			["fn","f3192"],
			["value","n",{"num":"8"}]
		])
});
