import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.independent'],
	description: 'Each call to render creates new instances: instance state of one render is not visible to the next',
	kind: 'runtime',
	modes: ['server'],
	testServer({ module, assert }) {
		const [a, b] = module.bodies();
		assert.htmlEqual(a, '<p>0</p>');
		assert.htmlEqual(b, '<p>0</p>');
	}
});
