import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.config-scope', 'ce.class.extend'],
	description:
		'The extend expression reads the value of a reassigned state variable of the module script (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-config-scope-extend-state');
		assert.equal(el.greet(), 'hi');
	}
});
