import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.client.transferred', 'api.hydratable.client.missing-prod'],
	description: 'In production mode, hydrating without the transferred values emits hydratable_missing_but_expected and calls fn; once the script of the head has run, hydratable returns the transferred value without calling fn (hydrate only: tests hydration)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { experimental: { async: true } },
	runtimeWarnings: ['hydratable_missing_but_expected'],
	html: '<p>server true</p>',
	async test({ target, instance, assert, document, logs, warnings }) {
		// the harness inserts the head without running its script, so the values were missing
		assert.deepEqual(logs, ['fn']);
		logs.length = 0;
		const script = document.head.querySelector('script');
		new Function(script.textContent)();
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		globalThis.__ssr18_side = 'client';
		try {
			const exports = hydrate(Self, { target: d });
			flushSync();
			assert.htmlEqual(d.innerHTML, '<p>server true</p>');
			assert.deepEqual(logs, []);
			assert.deepEqual(warnings, ['hydratable_missing_but_expected']);
			await unmount(exports);
		} finally {
			delete globalThis.__ssr18_side;
			delete window.__svelte;
			d.remove();
		}
	}
});
