import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.update-depth"],
	description: "effect_update_depth_exceeded is propagated to the nearest error boundary, which renders its failed snippet (client and hydrate)",
	kind: "runtime",
	modes: ["client","hydrate"],
	html: "<p>failed</p>",
	test({ assert, logs }) {
		assert.deepEqual(logs, ['onerror']);
	}
});
