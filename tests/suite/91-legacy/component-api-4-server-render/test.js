import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.v4.server-render'],
	description: 'With compatibility.componentApi 4, the server-compiled component has a static render(props, options) that renders with options.context and returns html and head',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { compatibility: { componentApi: 4 } },
	testServer({ module, assert }) {
		const result = module.Comp.render({ n: 3 }, { context: new Map([['k', 'ctx']]) });
		assert.htmlEqual(result.html, '<p>3 ctx</p>');
		assert.htmlEqual(result.head, '<title>t3</title>');
	}
});
