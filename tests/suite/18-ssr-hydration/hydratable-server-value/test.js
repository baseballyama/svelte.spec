import { defineTest } from '#harness';

/** parses server output with the DOM, so that the serialization of the markup (quoting, attribute order) is not compared */
const parse = (html) => {
	const t = document.createElement('template');
	t.innerHTML = html;
	return t.content;
};

export default defineTest({
	spec: ['api.hydratable.server.value', 'api.hydratable.server.same-key', 'api.hydratable.server.script', 'api.hydratable.csp.none', 'api.hydratable.client.transferred'],
	description: 'On the server, hydratable calls fn once per key and returns the first value for the same key, and the head starts with one script; once that script has run, a hydrating client receives an equal copy of every value without calling fn (server and hydrate: the hydrate mode runs the script of the head itself)',
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<p>server server</p>',
	runtimeWarnings: { hydrate: ['hydratable_missing_but_expected', 'hydratable_missing_but_expected', 'hydratable_missing_but_expected'] },
	testServer({ head, assert, logs }) {
		assert.equal(logs.filter((l) => l === 'fn1').length, 1);
		assert.ok(logs.includes('same true'));
		const parsed = parse(head);
		assert.equal(parsed.firstElementChild?.tagName, 'SCRIPT');
		assert.equal(parsed.querySelectorAll('script').length, 1);
		assert.equal(parsed.querySelector('script').hasAttribute('nonce'), false);
	},
	async test({ target, instance, assert, document, logs }) {
		// the harness inserts the head without running its script: the values were missing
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
			assert.htmlEqual(d.innerHTML, '<p>server server</p>');
			assert.deepEqual(logs.filter((l) => l.startsWith('fn')), []);
			const expected = { side: 'server', n: 1, d: new Date(0), s: new Set([1, 2]), m: new Map([['x', [1n, undefined, -0]]]) };
			assert.deepEqual(exports.values.a, expected);
			assert.deepEqual(exports.values.b, expected);
			assert.ok(Object.is(exports.values.a.m.get('x')[2], -0));
			assert.equal(exports.values.other, 'server');
			await unmount(exports);
		} finally {
			delete globalThis.__ssr18_side;
			delete window.__svelte;
			d.remove();
		}
	}
});
