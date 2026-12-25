import { defineTest } from '#harness';
import { runClient } from '../_lib/run.js';

export default defineTest({
	spec: ["api.hydratable.server.async-context","api.hydratable.server.isolation","api.hydratable.client.transferred"],
	description: "The server output transfers the entries of its own render: those made after an await in a child component, but not those of a render that the component started, for whose keys hydration has no value (hydrate only: needs the server output, whose script the test runs itself)",
	kind: 'runtime',
	modes: ['hydrate'],
	level: 'diagnostic',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeWarnings: { hydrate: [] },
	test: (ctx) => runClient(ctx, [
			{"hydrate":[{"call":"k","fn":{"label":"f3273","value":"no"},"caught":true},{"call":"late","fn":{"label":"f3274","value":"no"},"caught":true},{"call":"only other","fn":{"label":"f3275","value":"no"},"caught":true},{"child":[{"call":"late","fn":{"label":"f3276","value":"no"},"caught":true}]}],"found":true,"recover":true,"mismatch":false},
			{"call":"late","fn":{"label":"f3277","value":"client"},"caught":true}
		], [
			["value","k","main"],
			["value","late","late child"],
			["threw","only other",{"code":"hydratable_missing_but_required"}],
			["value","late","late child"],
			["fn","f3277"],
			["value","late","client"]
		])
});
