import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.type-string'],
	description: 'Attribute values of String and untyped props are passed unchanged, null after removal (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-attr-type-string');
		el.setAttribute('typed', '1');
		el.setAttribute('untyped', '');
		document.body.append(el);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>["1",""]</p>');
		el.removeAttribute('typed');
		el.removeAttribute('untyped');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>[null,null]</p>');
		el.remove();
	}
});
