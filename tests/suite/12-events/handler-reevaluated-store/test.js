import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.reevaluated'],
	description: 'A handler expression that is a store subscription ($store) is read at each dispatch: after store.set(newFn), the new function is called',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, flushSync }) {
		const [button, change] = target.querySelectorAll('button');
		button.click();
		change.click();
		flushSync();
		button.click();
		assert.deepEqual(logs, ['first', 'second']);
	}
});
