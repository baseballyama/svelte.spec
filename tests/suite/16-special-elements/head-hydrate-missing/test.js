import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.hydrate.missing'],
	description:
		'Hydrating a server output whose head content is not in document.head creates the svelte:head content in document.head, once, and still adopts the body (hydrate only: tests a crafted document head; development mode, so that a hydration warning would be seen)',
	kind: 'runtime',
	compileOptions: { dev: true },
	modes: ['hydrate'],
	html: '<button>0</button>',
	head: '<meta name="spec-missing" content="0">',
	async test({ target, instance, assert, document }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const server_html = target.innerHTML;
		// The head content of the harness's instance has been claimed by its hydration,
		// so document.head holds no server-rendered head content for a second instance.
		assert.equal(document.head.querySelectorAll('meta[name="spec-missing"]').length, 1);

		const d = document.createElement('div');
		d.innerHTML = server_html;
		document.body.appendChild(d);
		const button = d.querySelector('button');
		const exports = hydrate(Self, { target: d });
		flushSync();

		const metas = document.head.querySelectorAll('meta[name="spec-missing"]');
		assert.equal(metas.length, 2);
		assert.equal(document.head.lastElementChild, metas[1]);
		assert.equal(d.querySelector('button'), button);

		button.click();
		flushSync();
		assert.equal(metas[1].getAttribute('content'), '1');
		assert.equal(metas[0].getAttribute('content'), '0');

		await unmount(exports);
		d.remove();
		assert.equal(document.head.querySelectorAll('meta[name="spec-missing"]').length, 1);
	}
});
