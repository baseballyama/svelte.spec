import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.mount.context-copy'],
	description: 'setContext in the root instance is visible to its descendants but does not modify the Map given to mount',
	kind: 'runtime',
	modes: ['client'],
	test({ module, target, assert }) {
		const { html, keys } = module.run(target);
		assert.htmlEqual(html, '<p>G</p> <span>G by-root</span>');
		assert.deepEqual(keys, ['given']);
	}
});
