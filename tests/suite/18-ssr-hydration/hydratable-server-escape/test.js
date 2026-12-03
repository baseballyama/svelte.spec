import { defineTest } from '#harness';

/** parses server output with the DOM, so that the serialization of the markup (quoting, attribute order) is not compared */
const parse = (html) => {
	const t = document.createElement('template');
	t.innerHTML = html;
	return t.content;
};

const evil = '</script><script>alert(1)</script><!-- </SCRIPT';

export default defineTest({
	spec: ['api.hydratable.server.escape', 'api.hydratable.client.transferred'],
	description: 'The script of hydratable values does not contain </script or <!-- produced by serialized keys, strings or promise values, and the values are still transferred intact (server and hydrate: the hydrate mode runs the script of the head itself)',
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	runtimeWarnings: { hydrate: ['hydratable_missing_but_expected'] },
	testServer({ head, assert }) {
		// a </script in the text would end the element early and leave the rest of the text as other nodes
		const parsed = parse(head);
		assert.equal(parsed.children.length, 1);
		assert.equal(parsed.firstElementChild.tagName, 'SCRIPT');
		for (const n of parsed.childNodes) if (n.nodeType === 3) assert.equal(n.data.trim(), '');
		const text = parsed.firstElementChild.textContent;
		assert.ok(!/<\/script/i.test(text));
		assert.ok(!text.includes('<!--'));
	},
	async test({ target, instance, assert, document, logs }) {
		logs.length = 0;
		const scripts = document.head.querySelectorAll('script');
		assert.equal(scripts.length, 1);
		new Function(scripts[0].textContent)();
		const { hydrate, unmount, tick, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		try {
			const exports = hydrate(Self, { target: d });
			assert.equal(exports.v[evil], evil);
			assert.equal(await exports.v.p, evil);
			for (let i = 0; i < 5; i++) await tick();
			assert.deepEqual(logs, []);
			await unmount(exports);
		} finally {
			delete window.__svelte;
			d.remove();
		}
	}
});
