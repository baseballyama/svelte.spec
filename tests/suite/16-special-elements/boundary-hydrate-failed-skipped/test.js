import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.hydrate.failed', 'if.hydrate.mismatch'],
	description:
		'The server rendered the failed snippet of a boundary inside an if branch; on the client the if block takes the other branch, so hydration skips the boundary and the nodes after it: the server-rendered failed snippet and the following element are removed, the other branch is created and onerror is not called (as sveltejs/svelte error-boundary-hydrate-skip; hydrate only: server and client props differ)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>main</p>',
	async test({ instance, assert, document, logs }) {
		const { hydrate, unmount, flushSync, Child } = instance.api;
		const server_html = globalThis.__spec16_failed_skipped;
		delete globalThis.__spec16_failed_skipped;

		const d = document.createElement('div');
		d.innerHTML = server_html;
		document.body.appendChild(d);
		assert.htmlEqual(d.innerHTML, '<p>failed</p> <p>after</p> <p>end</p>');

		const exports = hydrate(Child, { target: d, props: { show: false } });
		flushSync();
		await Promise.resolve();
		flushSync();

		assert.htmlEqual(d.innerHTML, '<p>else</p> <p>end</p>');
		assert.deepEqual(logs, []);

		await unmount(exports);
		d.remove();
	}
});
