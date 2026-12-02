import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.write","derived.override"],
	description: "A teardown function that assigns a derived reads the assigned value afterwards (ported from runtime-runes/effect-teardown-derived-written)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.deepEqual(logs, [42]);
		button.click();
		flushSync();
		assert.deepEqual(logs, [42, 42]);
	}
});
