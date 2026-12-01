import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.define-hmr'],
	description: 'With the hmr option, evaluating the module of a custom element component whose tag is already defined neither throws nor replaces the definition, and creates no class (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, hmr: true },

	test({ assert, instance }) {
		assert.equal(customElements.get('ce-t-define-hmr'), instance.info.Existing);
		assert.equal(instance.info.element, undefined);
	}
});
