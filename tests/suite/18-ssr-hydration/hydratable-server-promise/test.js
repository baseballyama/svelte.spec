import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.promise', 'api.hydratable.client.transferred'],
	description: 'Promises in a hydratable value are awaited by the render and transferred, at any depth, as promises for their fulfillment values (server and hydrate: the hydrate mode runs the script of the head itself)',
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>server deep server</p>',
	runtimeWarnings: { hydrate: ['hydratable_missing_but_expected'] },
	async test({ target, instance, assert, document, logs }) {
		logs.length = 0;
		new Function(document.head.querySelector('script').textContent)();
		const { hydrate, unmount, flushSync, tick, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		globalThis.__ssr18_side = 'client';
		try {
			const exports = hydrate(Self, { target: d });
			const { data } = exports;
			assert.ok(data.a instanceof Promise);
			assert.ok(data.b instanceof Promise);
			assert.deepEqual(await data.a, { x: 'server' });
			const [deep] = await data.b;
			assert.ok(deep instanceof Promise);
			assert.equal(await deep, 'deep server');
			for (let i = 0; i < 5; i++) await tick();
			flushSync();
			assert.htmlEqual(d.innerHTML, '<p>server deep server</p>');
			assert.deepEqual(logs, []);
			await unmount(exports);
		} finally {
			delete globalThis.__ssr18_side;
			delete window.__svelte;
			d.remove();
		}
	}
});
