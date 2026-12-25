import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.boolean-inference'],
	description: 'When a var is declared several times, the initializer of its last declaration decides whether the type of a listed name is Boolean (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-boolean-inference-var-twice p="x" q="y"></ce-t-boolean-inference-var-twice>';
		await Promise.resolve();
		assert.htmlEqual(host.firstChild.shadowRoot.innerHTML, '<p>[true,"y",false,1]</p>');
		host.remove();
	}
});
