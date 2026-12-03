import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.unserializable', 'api.hydratable.server.value', 'api.hydratable.client.transferred'],
	description: 'A call of hydratable that throws because its value is not serializable adds no entry: a later call with the same key in the same render calls its fn and returns its value, and that value is the one transferred to the hydrating client (server and hydrate: the hydrate mode runs the script of the head itself)',
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<p>2</p>',
	// the harness hydration runs without the script of the head: the key is missing on the client
	runtimeWarnings: { hydrate: ['hydratable_missing_but_expected', 'hydratable_missing_but_expected'] },
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['fn1', 'threw', 'fn2']);
	},
	async test({ target, instance, assert, document, logs }) {
		logs.length = 0;
		new Function(document.head.querySelector('script').textContent)();
		const { hydrate, unmount, flushSync, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		try {
			const exports = hydrate(Self, { target: d });
			flushSync();
			// both calls receive the transferred value 2, without calling fn
			assert.deepEqual(logs, ['no throw']);
			assert.equal(exports.value, 2);
			assert.htmlEqual(d.innerHTML, '<p>2</p>');
			await unmount(exports);
		} finally {
			delete window.__svelte;
			d.remove();
		}
	}
});
