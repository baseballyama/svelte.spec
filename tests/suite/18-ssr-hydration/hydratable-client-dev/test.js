import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.client.transferred'],
	description: 'In development mode, once the script of the head has run, hydratable returns a deserialized copy of the value that the server transferred without calling fn (hydrate only: runs the script of the head itself)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true, experimental: { async: true } },
	async test({ target, instance, assert, document, logs }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		new Function(document.head.querySelector('script').textContent)();
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		globalThis.__ssr18_side = 'client';
		logs.length = 0;
		try {
			const exports = hydrate(Self, { target: d });
			flushSync();
			assert.htmlEqual(d.innerHTML, '<p>server true</p>');
			assert.deepEqual(logs, []);
			assert.deepEqual(exports.values.v, { side: 'server', d: new Date(0), n: [1n, -0, NaN] });
			assert.ok(Object.is(exports.values.v.n[1], -0));
			await unmount(exports);
		} finally {
			delete globalThis.__ssr18_side;
			delete window.__svelte;
			d.remove();
		}
	}
});
