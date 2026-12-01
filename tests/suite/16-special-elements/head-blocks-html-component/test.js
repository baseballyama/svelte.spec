import { defineTest } from '#harness';

function names(document) {
	return [...document.head.querySelectorAll('meta[name^="spec-"]')].map((m) => m.getAttribute('name'));
}

export default defineTest({
	spec: ['svelte-head.client.reactive', 'svelte-head.hydrate'],
	description: 'Blocks, {@html} tags and components in svelte:head are rendered into document.head, updated, and hydrated without duplicates',
	kind: 'runtime',
	html: '<button>toggle</button>',
	head: '<meta name="spec-if" content="yes"><meta name="spec-html" content="html"><meta name="spec-child" content="child">',
	test({ target, document, flushSync, assert }) {
		assert.deepEqual(names(document), ['spec-if', 'spec-html', 'spec-child']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(names(document), ['spec-else', 'spec-html', 'spec-child']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(names(document), ['spec-if', 'spec-html', 'spec-child']);
	}
});
