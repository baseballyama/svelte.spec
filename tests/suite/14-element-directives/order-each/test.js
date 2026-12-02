import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.order.tree', 'use.order.element', 'use.order.destroy'],
	description: 'Actions and attachments of the items of an each block run in document order and before those of the enclosing element; on removal they are destroyed in the same relative order',
	kind: 'runtime',
	html: '<button>hide</button><div><p></p><p></p></div>',
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, [['apply', 'p1'], ['attach', 'p1'], ['apply', 'p2'], ['attach', 'p2'], ['apply', 'outer']]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs.slice(5), [['destroy', 'p1'], ['cleanup', 'p1'], ['destroy', 'p2'], ['cleanup', 'p2'], ['destroy', 'outer']]);
	}
});
