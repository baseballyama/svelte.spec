import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.v4.server-render'],
	description: 'The static render method of a server-compiled component with compatibility.componentApi 4 can be called without options and with no props',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { compatibility: { componentApi: 4 } },
	testServer({ module, assert }) {
		assert.htmlEqual(module.Comp.render({ name: 'z' }).html, '<p>none z</p>');
		assert.htmlEqual(module.Comp.render().html, '<p>none x</p>');
		assert.equal(module.Comp.render().head, '');
	}
});
