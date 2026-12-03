import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.reflect.update', 'ce.reflect.same-value', 'sec-setinstanceprop'],
	description: 'Setting the observed attribute of a reflected prop to a value whose conversion is SafeEquals to the prop does not change the prop, so the attribute is not rewritten: "false" stays for a Boolean prop that is already true, "007" for a Number prop that is 7, and a second non-numeric String for a Number prop that is NaN (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-reflect-same-value');
		document.body.append(el);
		await Promise.resolve();
		el.setAttribute('on', '');
		el.setAttribute('n', '7');
		flushSync();
		assert.equal(el.getAttribute('on'), '');
		assert.equal(el.getAttribute('n'), '7');
		el.setAttribute('on', 'false');
		el.setAttribute('n', '007');
		flushSync();
		assert.equal(el.getAttribute('on'), 'false');
		assert.equal(el.getAttribute('n'), '007');
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>true 7</p>');
		el.setAttribute('n', 'x');
		flushSync();
		assert.equal(el.getAttribute('n'), 'NaN');
		el.setAttribute('n', 'y');
		flushSync();
		assert.equal(el.getAttribute('n'), 'y');
		el.remove();
	}
});
