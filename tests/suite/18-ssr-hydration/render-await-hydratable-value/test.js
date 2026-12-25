import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.context', 'api.render.thenable'],
	description:
		'A component that starts no asynchronous work but calls hydratable can be awaited, although reading its render result synchronously throws',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },

	async testServer({ module, assert }) {
		assert.throws(() => module.result().body);
		assert.htmlEqual((await module.result()).body, '<p>1</p>');
	}
});
