import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.props', 'api.render.props-default'],
	description: 'render of a legacy-mode component passes the props option to its exported props and $$props, runs reactive statements once, and without props every export takes its initial value (covers server-side-rendering/default-data-override)',
	kind: 'runtime',
	modes: ['server'],
	testServer({ module, assert }) {
		const { given, none, undef } = module.run();
		assert.htmlEqual(given, '<p>x 2 4 e</p>');
		assert.htmlEqual(none, '<p>fallback 0 0 none</p>');
		assert.htmlEqual(undef, '<p>fallback 0 0 none</p>');
	}
});
