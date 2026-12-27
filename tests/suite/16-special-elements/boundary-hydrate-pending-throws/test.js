import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update'],
	description:
		'An exception thrown while the pending snippet of a boundary is hydrated is handled by the boundary itself, not by the enclosing one, and what follows the boundary is hydrated (hydrate only; async mode; boundary-pending-first-throws has the same exception for mount)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<p>main</p>',
	async test({ instance, assert, document }) {
		const { hydrate, unmount, flushSync, Child } = instance.api;
		const server_html = globalThis.__spec16_pending_throws_html;
		delete globalThis.__spec16_pending_throws_html;
		const d = document.createElement('div');
		d.innerHTML = server_html;
		document.body.appendChild(d);
		assert.htmlEqual(d.innerHTML, '<p>loading</p><p>after</p>');
		const calls = [];
		const exports = hydrate(Child, {
			target: d,
			props: {
				load: () => {
					throw new Error('no');
				},
				log: (call) => calls.push(call)
			}
		});
		try {
			flushSync();
			await Promise.resolve();
			flushSync();
			assert.deepEqual(calls, ['inner no']);
			assert.htmlEqual(d.innerHTML, '<p>failed no</p><p>after</p>');
		} finally {
			await unmount(exports);
			d.remove();
		}
	}
});
