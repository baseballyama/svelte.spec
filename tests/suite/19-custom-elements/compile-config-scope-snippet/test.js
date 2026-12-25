import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.config-scope'],
	description:
		'The extend expression sees a snippet that is a binding of the module scope, and no other snippet (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	test({ assert }) {
		const { seen } = customElements.get('ce-t-config-scope-snippet');
		assert.deepEqual(seen, ['function', 'undefined']);
	}
});
