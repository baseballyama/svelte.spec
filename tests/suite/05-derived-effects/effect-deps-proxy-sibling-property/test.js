import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.deps.granularity"],
	description: "An effect that reads one property of a state proxy is not re-run when a sibling property is written; one that reads the length of a nested array re-runs on push but not when an element is replaced",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const [b, item, push, a] = target.querySelectorAll('button');
		b.click();
		flushSync();
		item.click();
		flushSync();
		assert.deepEqual(logs, [['a', 0], ['length', 1]]);
		push.click();
		flushSync();
		a.click();
		flushSync();
		assert.deepEqual(logs, [['a', 0], ['length', 1], ['length', 2], ['a', 1]]);
	}
});
