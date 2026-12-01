import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.attr.change', 'ce.reflect.boolean', 'ce.reflect.plain', 'ce.reflect.update'],
	description: 'Setting the observed attribute of a reflected prop updates the prop at the next flush, and the attribute is then rewritten from the converted prop value: "false" becomes "" for a Boolean, "007" becomes "7" for a Number (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-reflect-normalized');
		document.body.append(el);
		await Promise.resolve();
		el.setAttribute('on', 'false');
		el.setAttribute('n', '007');
		assert.equal(el.getAttribute('on'), 'false');
		assert.equal(el.getAttribute('n'), '007');
		flushSync();
		assert.equal(el.getAttribute('on'), '');
		assert.equal(el.getAttribute('n'), '7');
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true 7</p>');
		el.remove();
	}
});
