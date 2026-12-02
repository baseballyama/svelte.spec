import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.teardown.destroy"],
	description: "When a child component is destroyed because of a write, its teardown functions see the props from before that write (ported from runtime-runes/effect-teardown-derived)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const [increment, toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		assert.deepEqual(logs, [[0, 'hello']]);
		toggle.click();
		flushSync();
		increment.click();
		flushSync();
		increment.click();
		flushSync();
		assert.deepEqual(logs, [[0, 'hello'], [1, 'hello']]);
	}
});
