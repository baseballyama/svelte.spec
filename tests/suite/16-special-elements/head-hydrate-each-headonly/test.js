import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.hydrate'],
	description: 'Hydration claims the server-rendered head content of components that render nothing else, instantiated by an each block, without duplicating it',
	kind: 'runtime',
	html: '<button>inc</button>',
	head: '<meta name="spec-item-0" content="1"><meta name="spec-item-1" content="1">',
	test({ target, document, flushSync, assert }) {
		const metas = () => [...document.head.querySelectorAll('meta[name^="spec-item-"]')];
		assert.deepEqual(metas().map((m) => m.getAttribute('name')), ['spec-item-0', 'spec-item-1']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(metas().map((m) => m.getAttribute('content')), ['2', '2']);
	}
});
