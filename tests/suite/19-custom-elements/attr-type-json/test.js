import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.type-json'],
	description: 'Attribute values of Array and Object props are parsed with JSON.parse, null after removal; the empty String is passed unchanged (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const host = document.createElement('div');
		document.body.append(host);
		host.innerHTML = `<ce-t-attr-type-json list="[1,&quot;a&quot;]" obj='{"x":{"y":1}}'></ce-t-attr-type-json>`;
		const el = host.firstChild;
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true [1,"a"] {"x":{"y":1}}</p>');
		el.setAttribute('list', '[]');
		el.setAttribute('obj', 'null');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true [] null</p>');
		el.removeAttribute('list');
		el.setAttribute('obj', '{"z":2}');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>false null {"z":2}</p>');
		el.setAttribute('obj', '');
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>false null ""</p>');
		host.remove();
	}
});
