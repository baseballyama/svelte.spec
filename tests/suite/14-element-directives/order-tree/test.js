import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.order.tree"],
	description: "Actions and attachments of nested elements (also inside blocks and components) run before those of the enclosing element; others in document order",
	kind: 'runtime',
	html: '<section><div><span></span></div><em></em><b></b></section><p></p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['innermost', 'inner', 'in block', 'in child', 'outer', 'sibling']);
	}
});
