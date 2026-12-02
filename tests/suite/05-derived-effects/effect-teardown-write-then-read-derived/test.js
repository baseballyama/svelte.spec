import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.write"],
	description: "Deriveds read by a teardown function after it writes one of their dependencies reflect the write (ported from runtime-runes/effect-teardown-derived-dependency-written)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.deepEqual(logs, [{ a: 0, b: 0, c: 0 }, { a: 1, b: 1, c: 1 }]);
		button.click();
		flushSync();
		assert.deepEqual(logs, [{ a: 0, b: 0, c: 0 }, { a: 1, b: 1, c: 1 }, { a: 1, b: 1, c: 1 }, { a: 2, b: 4, c: 16 }]);
	}
});
