import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.client.missing-dev', 'api.hydratable.client.transferred'],
	description: 'In development mode, when the script of the head has run and transferred other keys, hydrating a hydratable whose key the server did not transfer throws hydratable_missing_but_required (port of runtime-runes/hydratable-error-on-missing; hydrate only: runs the script of the head itself)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeError: 'hydratable_missing_but_required',
	async test({ target, instance, document }) {
		const { hydrate, Self } = instance.api;
		new Function(document.head.querySelector('script').textContent)();
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		globalThis.__ssr18_side = 'client';
		try {
			hydrate(Self, { target: d });
		} finally {
			delete globalThis.__ssr18_side;
			delete window.__svelte;
			d.remove();
		}
	}
});
