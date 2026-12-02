import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.option-alone', 'ce.compile.define', 'ce.compile.element'],
	description: 'A customElement object with a tag in svelte:options makes the component a custom element component and defines the tag although the customElement compile option is false (client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],

	async test({ assert, instance }) {
		assert.equal(typeof instance.element, 'function');
		assert.equal(customElements.get('ce-t-option-alone-object'), instance.element);
		const el = document.createElement('ce-t-option-alone-object');
		el.setAttribute('name', 'you');
		document.body.append(el);
		await Promise.resolve();
		assert.equal(el.shadowRoot, null);
		assert.htmlEqual(el.innerHTML, '<p>hello you</p>');
		el.remove();
	}
});
