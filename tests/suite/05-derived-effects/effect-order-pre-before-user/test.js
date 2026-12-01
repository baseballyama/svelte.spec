import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.order.pre-before-user"],
	description: "In a flush, $effect.pre callbacks of all components run before any $effect callback, and pre effects run in tree order",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['parent pre 1', 'child pre 1', 'child effect 1', 'parent effect 1']);
	}
});
