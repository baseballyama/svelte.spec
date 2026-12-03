import { defineTest } from '#harness';

const selector = 'meta[name^="spec-identity"], link[rel="spec-identity-block"]';

export default defineTest({
	spec: ['svelte-head.hydrate'],
	description:
		'Hydration reuses the server-rendered head nodes (an element, an element in a block, the head content of a child component): after hydrate() the same node objects are in document.head, no copy is added, and updates apply to those nodes (hydrate only: the server output of a child component is placed in the document by the test)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>main</p>',
	async test({ instance, assert, document }) {
		const { hydrate, unmount, flushSync, Child } = instance.api;
		const { body, head } = globalThis.__spec16_head_identity;
		delete globalThis.__spec16_head_identity;

		const d = document.createElement('div');
		d.innerHTML = body;
		document.body.appendChild(d);
		document.head.insertAdjacentHTML('beforeend', head);

		const before = [...document.head.querySelectorAll(selector)];
		assert.equal(before.length, 3);

		const exports = hydrate(Child, { target: d });
		flushSync();

		const after = [...document.head.querySelectorAll(selector)];
		assert.equal(after.length, 3);
		for (const node of before) {
			assert.ok(after.includes(node), 'server-rendered ' + node.outerHTML + ' is reused');
			assert.ok(node.isConnected);
		}

		const meta = document.head.querySelector('meta[name="spec-identity"]');
		const inner = document.head.querySelector('meta[name="spec-identity-inner"]');
		const link = document.head.querySelector('link[rel="spec-identity-block"]');
		d.querySelector('button').click();
		flushSync();
		assert.equal(document.head.querySelector('meta[name="spec-identity"]'), meta);
		assert.equal(meta.getAttribute('content'), '1');
		assert.equal(inner.getAttribute('content'), '1');
		assert.equal(link.getAttribute('href'), '#1');
		assert.equal(document.head.querySelectorAll(selector).length, 3);

		await unmount(exports);
		d.remove();
		assert.equal(document.head.querySelectorAll(selector).length, 0);
	}
});
