import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.order.tree', 'reactivity.effect.order-update'],
	description: 'In a later flush, attachments of elements that are not nested run in the order in which their effects are created: the each block creates its new item before the attachment of the item that stays is applied again',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['attach 1 v1']);
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['attach 2 v2', 'attach 1 v2']);
	}
});
