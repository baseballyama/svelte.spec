import { defineTest } from '#harness';

/** asserts that `now` holds exactly the nodes of `saved`, by identity, in order */
const sameNodes = (assert, now, saved) => {
	assert.equal(now.length, saved.length);
	now.forEach((n, i) => assert.ok(n === saved[i], `node ${i} (${saved[i].nodeName}) was replaced`));
};

export default defineTest({
	spec: ['api.hydratable.client.transferred', 'api.hydratable.server.promise'],
	description: 'A hydrating client receives promises nested in promises and a string next to a promise as the server values, without calling fn, and shows them over the adopted elements (ports of runtime-runes/hydratable, hydratable-complex-nesting and hydratable-promise-placeholder-collision; hydrate only: runs the script of the head itself)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<p>server</p> <p>1 server</p>',
	runtimeWarnings: ['hydratable_missing_but_expected', 'hydratable_missing_but_expected'],
	async test({ target, instance, assert, document }) {
		new Function(document.head.querySelector('script').textContent)();
		const { hydrate, unmount, flushSync, tick, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const ps = [...d.querySelectorAll('p')];
		globalThis.__ssr18_side = 'client';
		try {
			const exports = hydrate(Self, { target: d });
			for (let i = 0; i < 10; i++) await tick();
			flushSync();
			assert.htmlEqual(d.innerHTML, '<p>server</p> <p>1 server</p>');
			sameNodes(assert, [...d.querySelectorAll('p')], ps);
			await unmount(exports);
		} finally {
			delete globalThis.__ssr18_side;
			delete window.__svelte;
			d.remove();
		}
	}
});
