import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.unresolved', 'api.hydratable.client.transferred'],
	description: 'A hydratable promise that the rendered content did not await emits unresolved_hydratable, and the render still waits for it and transfers its fulfillment value (server and hydrate: the hydrate mode runs the script of the head itself)',
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<p>x</p>',
	runtimeWarnings: { server: ['unresolved_hydratable'], hydrate: ['hydratable_missing_but_expected'] },
	async test({ target, instance, assert, document, logs }) {
		await instance.data;
		logs.length = 0;
		new Function(document.head.querySelector('script').textContent)();
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		globalThis.__ssr18_side = 'client';
		try {
			const exports = hydrate(Self, { target: d });
			flushSync();
			assert.equal(await exports.data, 'done server');
			assert.deepEqual(logs, []);
			await unmount(exports);
		} finally {
			delete globalThis.__ssr18_side;
			delete window.__svelte;
			d.remove();
		}
	}
});
