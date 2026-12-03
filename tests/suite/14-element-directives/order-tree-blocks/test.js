import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.order.tree'],
	description: 'Actions of elements that are not nested within one another run in document order across an if block, a plain sibling and elements nested in each items (ported from runtime-runes/lifecycle-render-order-for-children-6)',
	kind: 'runtime',
	html: '<p>0</p><p>1</p><div><p>2</p></div><div><p>3</p></div><div><p>4</p></div>',
	ssrHtml: '<p></p><p></p><div><p></p></div><div><p></p></div><div><p></p></div>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [0, 1, 2, 3, 4]);
	}
});
