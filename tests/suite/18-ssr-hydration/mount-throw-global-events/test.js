import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.throw', 'api.mount.throw-cleanup'],
	description: 'When mount throws, the event listeners that the component added to window, document and body are removed: a later click logs nothing (port of runtime-runes/event-global-mount-error-cleanup)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, target, assert, logs, flushSync }) {
		const error = module.run(target);
		assert.ok(error !== null && error === globalThis.__ssr18_boom);
		delete globalThis.__ssr18_boom;
		assert.htmlEqual(target.innerHTML, '');
		target.click();
		document.body.click();
		flushSync();
		assert.deepEqual(logs, []);
	}
});
