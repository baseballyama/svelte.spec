import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.client.reactive'],
	description: 'Attributes of elements in svelte:head are updated when state changes',
	kind: 'runtime',
	head: '<meta name="spec-test" content="one">',
	test({ target, document, flushSync, assert }) {
		target.querySelector('button').click();
		flushSync();
		const metas = document.head.querySelectorAll('meta[name="spec-test"]');
		assert.equal(metas.length, 1);
		assert.equal(metas[0].getAttribute('content'), 'two');
	}
});
