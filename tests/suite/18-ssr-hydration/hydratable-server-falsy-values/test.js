import { defineTest } from '#harness';

/** parses server output with the DOM, so that the serialization of the markup (quoting, attribute order) is not compared */
const parse = (html) => {
	const t = document.createElement('template');
	t.innerHTML = html;
	return t.content;
};

export default defineTest({
	spec: ['api.hydratable.server.value', 'api.hydratable.server.same-key', 'api.hydratable.server.script', 'api.hydratable.client.transferred'],
	description: 'Falsy hydratable values (undefined, null, 0, the empty string under the empty key, false, NaN) are entries like any other: a later call with a key whose value is undefined returns undefined, the head starts with the script, and a hydrating client receives each value without calling fn (server and hydrate: the hydrate mode runs the script of the head itself)',
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>undefined  0 [] false NaN undefined</p>',
	// without the script of the head, the harness hydration calls every fn on the client
	html: '<p>undefined  0 [] false NaN second</p>',
	runtimeWarnings: { hydrate: ['hydratable_missing_but_expected', 'hydratable_missing_but_expected', 'hydratable_missing_but_expected', 'hydratable_missing_but_expected', 'hydratable_missing_but_expected', 'hydratable_missing_but_expected', 'hydratable_missing_but_expected'] },
	testServer({ head, assert, logs }) {
		assert.deepEqual(logs, ['fn undef', 'fn nul', 'fn zero', 'fn empty-key', 'fn no', 'fn nan']);
		const parsed = parse(head);
		assert.equal(parsed.firstElementChild?.tagName, 'SCRIPT');
		assert.equal(parsed.querySelectorAll('script').length, 1);
	},
	async test({ target, instance, assert, document, logs }) {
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
			assert.deepEqual(logs, []);
			assert.equal(exports.values.undef, undefined);
			assert.equal(exports.values.nul, null);
			assert.ok(Object.is(exports.values.zero, 0));
			assert.equal(exports.values.empty, '');
			assert.equal(exports.values.no, false);
			assert.ok(Number.isNaN(exports.values.nan));
			assert.equal(exports.again, undefined);
			assert.htmlEqual(d.innerHTML, '<p>undefined  0 [] false NaN undefined</p>');
			await unmount(exports);
		} finally {
			delete globalThis.__ssr18_side;
			delete window.__svelte;
			d.remove();
		}
	}
});
