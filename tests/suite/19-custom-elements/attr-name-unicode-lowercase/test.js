import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.class.observed-attributes', 'ce.attr.name-default'],
	description: 'Prop names are lowercased with full Unicode lowercasing (String.prototype.toLowerCase), not only ASCII letters, in observedAttributes and when attributes are matched to props (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, instance }) {
		assert.deepEqual(instance.element.observedAttributes, ['äb', 'ab']);
		const el = document.createElement('ce-t-attr-unicode');
		el.setAttribute('äb', 'x');
		el.setAttribute('ab', 'y');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>x y</p>');
		el.setAttribute('äb', 'z');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>z y</p>');
		el.remove();
	}
});
