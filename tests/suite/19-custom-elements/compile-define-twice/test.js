import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.define-twice'],
	description: 'Evaluating the module of a second custom element component with a tag that is already defined throws the NotSupportedError of customElements.define (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, instance }) {
		await assert.rejects(instance.load(), (e) => e.name === 'NotSupportedError');
		assert.equal(customElements.get('ce-t-define-twice'), instance.element);
	}
});
