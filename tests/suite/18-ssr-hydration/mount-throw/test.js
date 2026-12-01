import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.throw'],
	description: 'When the instantiation throws, mount throws the exception and leaves the children of the target as they were',
	kind: 'runtime',
	modes: ['client'],
	test({ module, target, assert }) {
		const error = module.run(target);
		assert.ok(error instanceof Error);
		assert.equal(error.message, 'boom');
		assert.htmlEqual(target.innerHTML, '<b>existing</b>');
		assert.equal(target.childNodes.length, 1);
	}
});
