import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.hydrate.failed', 'svelte-boundary.hydrate.failed-onerror', 'svelte-boundary.transform-error'],
	description:
		'When the server rendered the failed snippet (with a server transformError) and the client hydrates with its own transformError, the client transformError is not called: the failed snippet and onerror receive the deserialized server value unchanged (hydrate only)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>main</p>',
	async test({ instance, assert, document, logs }) {
		const { hydrate, unmount, flushSync, Child } = instance.api;
		const server_html = globalThis.__spec16_no_retransform_html;
		delete globalThis.__spec16_no_retransform_html;
		const d = document.createElement('div');
		d.innerHTML = server_html;
		document.body.appendChild(d);
		assert.htmlEqual(d.innerHTML, '<p>failed S bad</p>');
		const calls = [];
		const exports = hydrate(Child, {
			target: d,
			props: { check: () => 'ok' },
			transformError: (error) => {
				calls.push(error);
				return { message: 'C ' + error.message };
			}
		});
		await Promise.resolve();
		flushSync();
		assert.deepEqual(calls, []);
		assert.deepEqual(logs, [['onerror', 'S bad']]);
		assert.htmlEqual(d.innerHTML, '<p>failed S bad</p>');
		await unmount(exports);
		d.remove();
	}
});
