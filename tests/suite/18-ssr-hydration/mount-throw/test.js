import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.throw'],
	description: 'When the instantiation throws, mount throws the exception and leaves no content of the component in the target',
	kind: 'runtime',
	modes: ['client'],
	test({ module, target, assert }) {
		const error = module.run(target);
		// the same exception object (its message is not compared: messages are implementation-defined)
		assert.ok(error !== null && error === globalThis.__ssr18_boom);
		delete globalThis.__ssr18_boom;
		assert.htmlEqual(target.innerHTML, '<b>existing</b>');
		assert.equal(target.children.length, 1);
		assert.equal(target.textContent, 'existing');
	}
});
