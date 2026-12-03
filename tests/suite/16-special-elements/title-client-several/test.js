import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.client-several', 'svelte-head.title.client', 'svelte-head.title.server'],
	description:
		'Several title elements (in a block and after it in the svelte:head of the main component, which is hoisted, then in the svelte:head of two child components): after mounting or hydration document.title is the text of the one instantiated last, which is also the one the server outputs; later, the title whose text changed last wins',
	kind: 'runtime',
	html: '<p>b</p><p>a</p><button>n</button><button>m</button>',
	head: '<title>A</title>',
	test({ target, flushSync, document, assert }) {
		assert.equal(document.title, 'A');
		const [n, m] = target.querySelectorAll('button');
		n.click();
		flushSync();
		assert.equal(document.title, 'B 1');
		m.click();
		flushSync();
		assert.equal(document.title, 'E 1');
		n.click();
		flushSync();
		assert.equal(document.title, 'B 2');
	}
});
