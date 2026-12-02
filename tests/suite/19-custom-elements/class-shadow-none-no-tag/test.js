import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.shadow-none', 'ce.compile.no-define', 'ce.lifecycle.target'],
	description: 'Ported from custom-elements-samples/no-tag-ce-options: a customElement object without tag defines nothing; registered by user code, shadow: "none" renders into the element (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert, instance }) {
		customElements.define('ce-t-shadow-none-no-tag', instance.element);
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = '<ce-t-shadow-none-no-tag name="world"></ce-t-shadow-none-no-tag>';
		await Promise.resolve();
		const el = host.firstChild;
		assert.equal(el.shadowRoot, null);
		assert.equal(el.querySelector('h1').textContent, 'Hello world!');
		host.remove();
	}
});
