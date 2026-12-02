import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.unresolved', 'api.hydratable.server.promise', 'api.hydratable.client.transferred'],
	description: 'A hydratable value with two promises, one awaited by the content and one awaited only inside a boundary with a pending snippet, emits one unresolved_hydratable; both fulfillment values are transferred, and the hydrating client shows them without calling fn (port of runtime-runes/hydratable-unused-keys and hydratable-unused-keys-nesting-partial; server and hydrate: the hydrate mode runs the script of the head itself)',
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<div>used value</div><div>Loading...</div>',
	runtimeWarnings: { server: ['unresolved_hydratable'], hydrate: ['hydratable_missing_but_expected'] },
	async test({ instance, assert, document, logs }) {
		const { hydrate, unmount, flushSync, tick, Self } = instance.api;
		await new Promise((r) => setTimeout(r, 20));
		const body = globalThis.__ssr18_body;
		assert.htmlEqual(body, '<div>used value</div><div>Loading...</div>');
		new Function(document.head.querySelector('script').textContent)();
		logs.length = 0;
		const d = document.createElement('div');
		d.innerHTML = body;
		document.body.appendChild(d);
		globalThis.__ssr18_side = 'client';
		try {
			const exports = hydrate(Self, { target: d });
			for (let i = 0; i < 10; i++) await tick();
			await new Promise((r) => setTimeout(r, 20));
			flushSync();
			assert.htmlEqual(d.innerHTML, '<div>used value</div><div>unused value</div>');
			assert.deepEqual(logs, []);
			await unmount(exports);
		} finally {
			delete globalThis.__ssr18_side;
			delete globalThis.__ssr18_body;
			delete window.__svelte;
			d.remove();
		}
	}
});
