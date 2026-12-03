import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.transform-error', 'svelte-boundary.catch.render'],
	description:
		'An exception thrown on the client while the content of a boundary is hydrated is passed through the transformError option of hydrate: onerror and the failed snippet receive the transformed value (hydrate only: Child is hydrated by hand with that option)',
	kind: 'runtime',
	modes: ['hydrate'],
	html: '<p>main</p>',
	async test({ instance, assert, document, logs }) {
		const { hydrate, unmount, flushSync, Child } = instance.api;
		const server_html = globalThis.__spec16_hydrate_transform_html;
		delete globalThis.__spec16_hydrate_transform_html;
		const d = document.createElement('div');
		d.innerHTML = server_html;
		document.body.appendChild(d);
		assert.htmlEqual(d.innerHTML, '<span>server</span>');
		const calls = [];
		const exports = hydrate(Child, {
			target: d,
			transformError: (error) => {
				calls.push(error.message);
				return { message: 'T ' + error.message };
			}
		});
		flushSync();
		await Promise.resolve();
		flushSync();
		assert.deepEqual(calls, ['oops']);
		assert.deepEqual(logs, [['onerror', 'T oops']]);
		assert.htmlEqual(d.innerHTML, '<p>failed: T oops</p>');
		await unmount(exports);
		d.remove();
	}
});
