import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.outside', 'context.get'],
	description:
		'getContext called after an await in an async function during server rendering throws, and never returns the context of another render in progress (server only: about concurrent renders)',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },

	async testServer({ module, assert }) {
		assert.equal(await module.run(), 'error');
	}
});
