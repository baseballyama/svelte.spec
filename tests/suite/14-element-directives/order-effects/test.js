import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.order.effects"],
	description: "On mount, actions and attachments run after $effect.pre, after the $effects of child components inside the element, and before the top-level $effects of the component",
	kind: 'runtime',
	html: '<div><span></span><b></b></div>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['pre', 'attachment', 'child effect', 'action', 'effect']);
	}
});
