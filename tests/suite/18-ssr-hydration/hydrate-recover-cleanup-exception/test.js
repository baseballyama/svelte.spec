import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.recover-cleanup', 'api.hydrate.user-exception'],
	description: 'When a user exception thrown by a child during hydration makes hydrate mount the component instead, the listeners of svelte:window, svelte:document and svelte:body added by the failed attempt are removed: one click runs each handler of the mounted instance once (hydrate only: tests hydrate failures)',
	kind: 'runtime',
	modes: ['hydrate'],
	async test({ target, instance, assert, document, logs, flushSync }) {
		const { hydrate, unmount, Self } = instance.api;
		const html = target.innerHTML;
		// the instance hydrated by the harness has its own listeners: remove it first
		await unmount(instance);
		const d = document.createElement('div');
		d.innerHTML = html;
		document.body.appendChild(d);
		globalThis.__ssr18_fail = 1;
		try {
			const exports = hydrate(Self, { target: d });
			flushSync();
			assert.htmlEqual(d.innerHTML, '<p>root</p> <p>child</p>');
			logs.length = 0;
			d.click();
			flushSync();
			assert.deepEqual(logs, ['body', 'document', 'window']);
			await unmount(exports);
			logs.length = 0;
			d.click();
			flushSync();
			assert.deepEqual(logs, []);
		} finally {
			delete globalThis.__ssr18_fail;
			d.remove();
		}
	}
});
