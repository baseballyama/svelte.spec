import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.client.not-hydrating'],
	description: 'Outside of hydration, hydratable calls fn and returns its result even when the server values have been transferred: in a function of a hydrated instance called after hydration, and in an instance created by mount (hydrate only: needs the server output and its script)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { experimental: { async: true } },
	runtimeWarnings: ['hydratable_missing_but_expected'],
	async test({ target, assert, document, logs, instance }) {
		logs.length = 0;
		new Function(document.head.querySelector('script').textContent)();
		const { hydrate, mount, unmount, flushSync, Self } = instance.api;
		const server_html = target.innerHTML;
		const d = document.createElement('div');
		document.body.appendChild(d);
		globalThis.__ssr18_side = 'client';
		try {
			d.innerHTML = server_html;
			const hydrated = hydrate(Self, { target: d });
			flushSync();
			assert.htmlEqual(d.innerHTML, '<p>server</p>');
			assert.deepEqual(logs, []);
			assert.equal(hydrated.later(), 'later client');
			assert.deepEqual(logs, ['fn later']);
			await unmount(hydrated);
			logs.length = 0;

			const mounted = mount(Self, { target: d });
			flushSync();
			assert.htmlEqual(d.innerHTML, '<p>client</p>');
			assert.deepEqual(logs, ['fn']);
			await unmount(mounted);
		} finally {
			delete globalThis.__ssr18_side;
			delete window.__svelte;
			d.remove();
		}
	}
});
