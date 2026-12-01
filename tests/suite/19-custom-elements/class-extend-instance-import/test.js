import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.config-scope'],
	description: 'The extend expression can refer to a binding imported by the instance script, even when the component has no module script (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	test({ assert }) {
		assert.equal(document.createElement('ce-t-extend-import').hello(), 'hi');
	}
});
