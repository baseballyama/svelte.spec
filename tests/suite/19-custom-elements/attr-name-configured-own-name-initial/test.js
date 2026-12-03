import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.attributes', 'ce.attr.name-configured'],
	description: 'When the instance is created, every attribute present on the host is mapped through PropNameForAttribute and converted, including an attribute with the own name of a prop whose configured attribute differs (it is not observed, but it still gives the initial value); a configured attribute present at the same time wins, because attributeChangedCallback already stored its value (step 8 skips names that have a stored value); later changes of the own-name attribute are ignored (client only: the host is created with document.createElement)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const a = document.createElement('ce-t-attr-own-name-initial');
		a.setAttribute('value', '12');
		document.body.append(a);
		await Promise.resolve();
		assert.htmlEqual(a.shadowRoot.innerHTML, '<p>number 12</p>');
		a.setAttribute('value', '5');
		flushSync();
		assert.htmlEqual(a.shadowRoot.innerHTML, '<p>number 12</p>');
		a.remove();

		const b = document.createElement('ce-t-attr-own-name-initial');
		b.setAttribute('value', '12');
		b.setAttribute('data-value', '3');
		document.body.append(b);
		await Promise.resolve();
		assert.htmlEqual(b.shadowRoot.innerHTML, '<p>number 3</p>');
		b.remove();
	}
});
