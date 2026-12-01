import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.client.destroy'],
	description: 'Head content is removed when its component is destroyed',
	kind: 'runtime',
	test({ target, document, flushSync, assert }) {
		assert.equal(document.head.querySelectorAll('[name="spec-test"], [rel="spec-test"]').length, 2);
		target.querySelector('button').click();
		flushSync();
		assert.equal(document.head.querySelectorAll('[name="spec-test"], [rel="spec-test"]').length, 0);
	}
});
