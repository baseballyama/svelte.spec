import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.throw', 'api.mount.throw-cleanup'],
	description: 'In legacy mode, when mount throws, the listeners that the component added to window, document and body with on: directives and with a bind:innerWidth binding of svelte:window are removed: later click and resize events log nothing (client only: tests mount)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, target, assert, logs, flushSync, window }) {
		const error = module.run(target);
		assert.ok(error !== null && error === globalThis.__ssr18_boom);
		delete globalThis.__ssr18_boom;
		assert.htmlEqual(target.innerHTML, '');
		logs.length = 0;
		target.click();
		document.body.click();
		window.dispatchEvent(new window.Event('resize'));
		flushSync();
		assert.deepEqual(logs, []);
	}
});
