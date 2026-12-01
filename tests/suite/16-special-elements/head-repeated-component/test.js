import { defineTest } from '#harness';

function metas(document) {
	return [...document.head.querySelectorAll('meta[name^="spec-item-"]')];
}

export default defineTest({
	spec: ['svelte-head.client.reactive', 'svelte-head.hydrate'],
	description: 'Each instance of a component with svelte:head has its own head content; hydration claims each instance\'s nodes without duplicating them',
	kind: 'runtime',
	html: '<p>0</p><p>1</p><button>inc</button>',
	head: '<meta name="spec-item-0" content="1"><meta name="spec-item-1" content="1">',
	test({ target, document, flushSync, assert }) {
		const before = metas(document);
		assert.deepEqual(before.map((m) => m.getAttribute('name') + '=' + m.getAttribute('content')), ['spec-item-0=1', 'spec-item-1=1']);
		target.querySelector('button').click();
		flushSync();
		const after = metas(document);
		assert.equal(after.length, 2);
		assert.equal(after[0], before[0]);
		assert.equal(after[1], before[1]);
		assert.deepEqual(after.map((m) => m.getAttribute('content')), ['2', '2']);
	}
});
