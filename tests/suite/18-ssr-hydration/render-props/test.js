import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.props', 'api.render.props-default'],
	description: 'render passes the props option to the root instance, and an empty props object when it is omitted',
	kind: 'runtime',
	modes: ['server'],
	testServer({ module, assert }) {
		assert.htmlEqual(module.body({ props: { name: 'world', count: 2 } }), '<p>world 2</p>');
		assert.htmlEqual(module.body({}), '<p>fallback </p>');
		assert.htmlEqual(module.body(), '<p>fallback </p>');
	}
});
