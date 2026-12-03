import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.throw', 'api.mount.throw-cleanup'],
	description: 'In development mode, when a later sibling throws during mount, the event listeners that a descendant instance (inside an if block) added to window, document and body are removed: a later click logs nothing (client only: tests mount)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	test({ module, target, assert, logs, flushSync }) {
		const error = module.run(target);
		// the same exception object (development mode may add information to its message)
		assert.equal(error, globalThis.__ssr18_boom);
		delete globalThis.__ssr18_boom;
		assert.htmlEqual(target.innerHTML, '');
		target.click();
		document.body.click();
		flushSync();
		assert.deepEqual(logs, []);
	}
});
