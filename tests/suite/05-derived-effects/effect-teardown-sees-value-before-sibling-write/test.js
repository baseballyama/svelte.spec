import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values"],
	description: "A teardown function called because of writes made by an earlier effect of the same flush sees the value from before those writes (ported from runtime-runes/effect-teardown-sibling-nullpointer)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['up:1', 'down:1']);
	}
});
