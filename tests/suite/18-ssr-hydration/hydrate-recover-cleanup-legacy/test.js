import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.recover-cleanup', 'api.hydrate.user-exception'],
	description: 'In legacy mode, when a user exception thrown by a child during hydration makes hydrate mount the component instead, the listeners that the failed attempt added with on: directives of svelte:window, svelte:document and svelte:body and with a bind:innerWidth binding are removed: one click or resize event runs each handler of the mounted instance once (hydrate only: tests hydrate failures)',
	kind: 'runtime',
	modes: ['hydrate'],
	async test({ target, instance, assert, document, logs, flushSync, window }) {
		const { hydrate, unmount, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		globalThis.__ssr18_fail = 1;
		try {
			// only the instances created with listen: true log; the instance hydrated by the harness does not
			const exports = hydrate(Self, { target: d, props: { listen: true } });
			flushSync();
			assert.equal(globalThis.__ssr18_fail, 0);
			assert.htmlEqual(d.innerHTML, '<p>root</p> <p>child</p>');
			logs.length = 0;
			d.click();
			flushSync();
			assert.deepEqual(logs, ['body', 'document', 'window']);
			logs.length = 0;
			window.dispatchEvent(new window.Event('resize'));
			flushSync();
			assert.deepEqual(logs.toSorted(), ['resize', 'width']);
			await unmount(exports);
			logs.length = 0;
			d.click();
			window.dispatchEvent(new window.Event('resize'));
			flushSync();
			assert.deepEqual(logs, []);
		} finally {
			delete globalThis.__ssr18_fail;
			d.remove();
		}
	}
});
