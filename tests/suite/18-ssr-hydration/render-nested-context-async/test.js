import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.context', 'api.render.independent'],
	description: 'In an awaited render in async mode, a render performed during another render does not see the contexts of the outer render (neither its context option nor setContext of the outer instance), whether or not it is given its own context option, while a child of the outer instance sees both (port of server-side-rendering/constructor-prefer-passed-context)',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert }) {
		assert.htmlEqual(await module.run(), '<div><p>false false O</p></div> <div><p>false false none</p></div> <p>true true none</p>');
	}
});
