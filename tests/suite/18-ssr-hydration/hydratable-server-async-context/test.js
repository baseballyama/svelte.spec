import { defineTest } from '#harness';

/** parses server output with the DOM, so that the serialization of the markup (quoting, attribute order) is not compared */
const parse = (html) => {
	const t = document.createElement('template');
	t.innerHTML = html;
	return t.content;
};

export default defineTest({
	spec: ['api.hydratable.server.async-context'],
	description: 'hydratable called after an await in an instance script, and after an await in the instance script of a child component, belongs to the render: it does not throw, and the script of the head transfers both values, which a hydrating client then receives without calling fn (server and hydrate: the hydrate mode runs the script of the head itself)',
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<p>after server</p> <span>child server</span>',
	testServer({ assert, logs, head }) {
		assert.deepEqual(logs.toSorted(), ['fn after', 'fn child']);
		const parsed = parse(head);
		assert.equal(parsed.firstElementChild?.tagName, 'SCRIPT');
		assert.equal(parsed.querySelectorAll('script').length, 1);
	},
	async test({ target, instance, assert, document, logs }) {
		const { hydrate, unmount, flushSync, Self } = instance.api;
		// let the instance hydrated by the harness (which ran without the script) finish its asynchronous work
		await new Promise((r) => setTimeout(r, 30));
		flushSync();
		new Function(document.head.querySelector('script').textContent)();
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		globalThis.__ssr18_side = 'client';
		logs.length = 0;
		try {
			const exports = hydrate(Self, { target: d });
			assert.deepEqual(exports.values.early, { after: 'after server', child: 'child server' });
			await new Promise((r) => setTimeout(r, 30));
			flushSync();
			assert.htmlEqual(d.innerHTML, '<p>after server</p> <span>child server</span>');
			assert.deepEqual(logs, []);
			await unmount(exports);
		} finally {
			delete globalThis.__ssr18_side;
			delete window.__svelte;
			d.remove();
		}
	}
});
