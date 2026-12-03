import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.reflect.boolean', 'ce.reflect.remove', 'ce.reflect.no-feedback'],
	description: 'A reflected Boolean prop set by the instance to a value that is not a Boolean is reflected as present when the value is neither undefined nor null (0, the empty String and NaN give an empty attribute) and removed for undefined and null; the prop keeps the assigned value (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-reflect-boolean-falsy');
		document.body.append(el);
		await Promise.resolve();
		assert.equal(el.hasAttribute('on'), false);
		const click = (c) => {
			el.shadowRoot.querySelector('.' + c).click();
			flushSync();
		};
		click('zero');
		assert.equal(el.getAttribute('on'), '');
		assert.equal(el.on, 0);
		click('null');
		assert.equal(el.hasAttribute('on'), false);
		click('empty');
		assert.equal(el.getAttribute('on'), '');
		assert.equal(el.on, '');
		click('undefined');
		assert.equal(el.hasAttribute('on'), false);
		click('nan');
		assert.equal(el.getAttribute('on'), '');
		assert.ok(Number.isNaN(el.on));
		assert.equal(el.shadowRoot.querySelector('p').textContent, 'number');
		el.remove();
	}
});
