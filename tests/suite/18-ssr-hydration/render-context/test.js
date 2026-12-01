import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.context', 'api.render.context-copy'],
	description: 'The context option of render is visible to the root instance and its descendants, and is not modified by setContext',
	kind: 'runtime',
	modes: ['server'],
	testServer({ module, assert }) {
		const { body, keys } = module.run();
		assert.htmlEqual(body, '<p>A true false B</p> <span>A by-root</span>');
		assert.deepEqual(keys, ['a', 'b']);
	}
});
