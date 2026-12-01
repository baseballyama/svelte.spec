import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.event-attribute'],
	description:
		'An event attribute of a defined custom element adds a listener even when the element has a setter of that name (onfoo) or inherits one (onclick); the setter is not called and no attribute is set, while a non-event attribute (data) still goes through SetCustomElementData',
	kind: 'runtime',
	html: '<ce-t-data-event-attr data="0"></ce-t-data-event-attr><output>0</output>',

	async test({ assert, flushSync, target, window }) {
		const el = target.querySelector('ce-t-data-event-attr');
		const [output] = target.querySelectorAll('output');
		el.dispatchEvent(new window.Event('foo'));
		flushSync();
		assert.equal(output.textContent, '1');
		el.click();
		flushSync();
		assert.equal(output.textContent, '11');
		assert.equal(el.calls, undefined);
		assert.equal(el.onclick, null);
		assert.equal(el.hasAttribute('onfoo'), false);
		assert.equal(el.hasAttribute('onclick'), false);
		assert.equal(el.getAttribute('data'), '11');
	}
});
