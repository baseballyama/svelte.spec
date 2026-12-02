import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.order.element', 'use.order.tree', 'use.order.destroy', 'attach.legacy'],
	description: 'In legacy mode actions and attachments run inner first, then in source order per element, then in document order; on removal they run after the elements are removed, in the same order',
	kind: 'runtime',
	html: '<button>hide</button><section><span></span></section><p></p>',
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, [['apply', 'inner'], ['apply', 'a'], ['attach', 'b'], ['apply', 'c'], ['attach', 'sibling']]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs.slice(5), [
			['destroy', 'inner', false],
			['destroy', 'a', false],
			['cleanup', 'b', false],
			['destroy', 'c', false],
			['cleanup', 'sibling', false]
		]);
	}
});
