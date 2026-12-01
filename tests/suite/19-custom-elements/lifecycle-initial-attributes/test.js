import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.attributes', 'ce.attr.change-before'],
	description: 'Attributes present at creation become converted props, except where a property assignment stored a later value (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-initial-attributes');
		el.setAttribute('a', 'from attribute');
		el.a = 'from property';
		el.setAttribute('b', 'b attr');
		el.setAttribute('count', '42');
		assert.equal(el.count, 42);
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>from property b attr number 42</p>');
		el.remove();
	}
});
