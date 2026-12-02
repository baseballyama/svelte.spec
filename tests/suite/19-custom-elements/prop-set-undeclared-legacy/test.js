import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.prop.set-undeclared', 'ce.reflect.declared-only', 'ce.attr.type-number'],
	description: 'In legacy mode, a prop only listed in the props configuration reaches $$props and $$restProps; setting its property updates them at the next flush, its attribute is converted with its type, and it is not reflected (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-undeclared-legacy');
		el.setAttribute('listed', '007');
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>d 7 7</p>');
		assert.equal(el.getAttribute('listed'), '007');
		el.listed = 8;
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>d 7 7</p>');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>d 8 8</p>');
		assert.equal(el.getAttribute('listed'), '007');
		el.remove();
	}
});
