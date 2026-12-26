import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.update', 'ce.data.update'],
	description: "An attribute of a custom element whose expression is evaluated again with the same value is not assigned again to the setter of the element (client only: custom element registry)",
	kind: 'runtime',
	modes: ['client'],

	async test({ target, assert, flushSync, logs }) {
		const [add, flip] = target.querySelectorAll('button');
		add.click();
		flushSync();
		flip.click();
		flushSync();
		assert.deepEqual(target.firstElementChild.calls, [['foo', 1], ['foo', 0]]);
	}
});
