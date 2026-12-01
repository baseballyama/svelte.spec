import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.order.destroy"],
	description: "When an element is destroyed it is removed from the document first, then action destroy functions and attachment cleanups run in application order",
	kind: 'runtime',
	html: '<button>hide</button><div><span></span></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [
			['destroy inner', false],
			['cleanup inner', false],
			['destroy a', false],
			['cleanup b', false],
			['destroy c', false]
		]);
	}
});
