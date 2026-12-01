import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.hoisted'],
	description: 'The svelte:head of a component is instantiated before the rest of its template, so before the head content of its children',
	kind: 'runtime',
	head: '<meta name="spec-main"><meta name="spec-a">',
	test({ document, assert }) {
		assert.deepEqual([...document.head.querySelectorAll('meta')].map((m) => m.name), ['spec-main', 'spec-a']);
	}
});
