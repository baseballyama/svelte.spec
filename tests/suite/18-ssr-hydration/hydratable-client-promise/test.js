import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.client.transferred'],
	description: 'A component that awaits a promise returned by hydratable receives, during hydration, a promise for the server value: fn is not called, the server value is shown and the server-rendered element is adopted (hydrate only: runs the script of the head itself)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { experimental: { async: true } },
	runtimeWarnings: ['hydratable_missing_but_expected'],
	async test({ target, instance, assert, document, logs }) {
		logs.length = 0;
		new Function(document.head.querySelector('script').textContent)();
		const { hydrate, unmount, flushSync, tick, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const p = d.querySelector('p');
		globalThis.__ssr18_side = 'client';
		try {
			const exports = hydrate(Self, { target: d });
			for (let i = 0; i < 5; i++) await tick();
			flushSync();
			assert.htmlEqual(d.innerHTML, '<p>server</p>');
			assert.equal(d.querySelector('p'), p);
			assert.deepEqual(logs, []);
			await unmount(exports);
		} finally {
			delete globalThis.__ssr18_side;
			delete window.__svelte;
			d.remove();
		}
	}
});
