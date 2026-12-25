import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.sync-independent-step', 'async.ssr.sync-invalid', 'api.render.result'],
	description:
		'A synchronous read of a component whose script is suspended succeeds when no template content depends on a suspended step, and throws when some content does',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },

	async testServer({ module, assert, level }) {
		assert.htmlEqual(module.body('Independent'), '<p>P</p>');
		assert.throws(
			() => module.body('Dependent'),
			(e) => level === 'language' || e.message.includes('await_invalid')
		);
		assert.htmlEqual((await module.result('Independent')).body, '<p>P</p>');
		assert.htmlEqual((await module.result('Dependent')).body, '<p>P</p><i>1</i>');
	}
});
