import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.context', 'api.render.context-copy'],
	description: 'In an awaited render, contexts set before an await in the instance script stay visible after it, in a template expression that awaits, and in a child that sets the same key for itself; the context option stays visible to the child after its own await (port of server-side-rendering/context)',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert }) {
		assert.htmlEqual(await module.run(), '<div>value</div> <div>value</div> <div>child value G</div>');
	}
});
