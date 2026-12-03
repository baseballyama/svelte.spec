import { defineTest } from '#harness';

/** asserts that `now` holds exactly the nodes of `saved`, by identity, in order */
const sameNodes = (assert, now, saved) => {
	assert.equal(now.length, saved.length);
	now.forEach((n, i) => assert.ok(n === saved[i], `node ${i} (${saved[i].nodeName}) was replaced`));
};

export default defineTest({
	spec: ['api.hydratable.server.isolation'],
	description: 'A render started during another render runs concurrently with it and has its own hydratable table: it gets its own value for a key that both use, and the head of the outer render transfers only the outer entries, so the hydrating client receives the outer value for the shared key and has no value for the key that only the inner render used (production mode: hydratable_missing_but_expected, then fn is called). Observed through hydration, not through the text of the script (server mode checks the output; hydrate mode runs the script of the head itself and hydrates a copy of the server output)',
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>main server</p> <p>not called</p> <p>other</p>',
	// harness hydration without the script: both keys missing; hydration of the copy: only other_only missing
	runtimeWarnings: ['hydratable_missing_but_expected', 'hydratable_missing_but_expected', 'hydratable_missing_but_expected'],
	async test({ target, instance, assert, document }) {
		new Function(document.head.querySelector('script').textContent)();
		const { hydrate, unmount, flushSync, tick, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		assert.htmlEqual(d.innerHTML, '<p>main server</p> <p>not called</p> <p>other</p>');
		const ps = [...d.querySelectorAll('p')];
		globalThis.__ssr18_side = 'client';
		try {
			const exports = hydrate(Self, { target: d });
			for (let i = 0; i < 10; i++) await tick();
			flushSync();
			// shared key: the outer value; key of the inner render only: not transferred, so fn ran on the client
			assert.htmlEqual(d.innerHTML, '<p>main server</p> <p>fn client</p> <p></p>');
			sameNodes(assert, [...d.querySelectorAll('p')], ps);
			await unmount(exports);
		} finally {
			delete globalThis.__ssr18_side;
			delete window.__svelte;
			d.remove();
		}
	}
});
