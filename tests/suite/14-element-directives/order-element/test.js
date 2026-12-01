import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.order.element"],
	description: "Actions and attachments of one element run in source order, interleaved",
	kind: 'runtime',
	html: '<div></div>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['a', 'b', 'c', 'd', 'e']);
	}
});
