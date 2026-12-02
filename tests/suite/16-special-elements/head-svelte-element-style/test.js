import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.client.reactive', 'svelte-head.hydrate', 'svelte-element.create'],
	description: 'A svelte:element in svelte:head is created (or claimed when hydrating) in document.head and its content updates',
	kind: 'runtime',
	compileOptions: { dev: false },
	html: '<button>blue</button>',
	head: '<style type="text/css">body { color: red; }</style>',
	test({ target, document, flushSync, assert }) {
		const styles = () => [...document.head.querySelectorAll('style[type="text/css"]')];
		assert.equal(styles().length, 1);
		assert.equal(styles()[0].textContent, 'body { color: red; }');
		target.querySelector('button').click();
		flushSync();
		assert.equal(styles().length, 1);
		assert.equal(styles()[0].textContent, 'body { color: blue; }');
	}
});
