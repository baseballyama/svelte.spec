import { defineTest } from '#harness';

export default defineTest({
	spec: ["debug.log", "debug.rerun", "debug.syntax"],
	description: "A debug tag logs a snapshot of its arguments once and again whenever one of them changes, including deep changes",
	kind: "runtime",
	modes: ["client", "hydrate"],

	test({ target, assert, flushSync, logs }) {
		const [a, deep, other] = target.querySelectorAll('button');
		assert.deepEqual(logs, [{ a: 1, o: { deep: { v: 1 } } }]);
		a.click();
		flushSync();
		deep.click();
		flushSync();
		other.click();
		flushSync();
		assert.deepEqual(logs, [
			{ a: 1, o: { deep: { v: 1 } } },
			{ a: 2, o: { deep: { v: 1 } } },
			{ a: 2, o: { deep: { v: 2 } } }
		]);
	}
});
