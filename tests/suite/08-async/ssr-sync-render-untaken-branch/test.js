import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.sync-invalid', 'async.expr.untaken-branch'],
	description: 'Reading the result of render() synchronously succeeds when the only await of the template is in a branch that is not rendered',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },

	testServer({ assert, module }) {
		assert.htmlEqual(module.sync_body(), '<p>static</p>');
	}
});
