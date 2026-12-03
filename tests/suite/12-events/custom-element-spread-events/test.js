import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.custom-element', 'event.spread.handler'],
	description: 'on-prefixed properties of a spread on a custom element are event handlers, not properties (including the onclick IDL attribute) or attributes of the element',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<x-spread-widget></x-spread-widget>',
	test({ target, assert, logs, window }) {
		const el = target.querySelector('x-spread-widget');
		el.dispatchEvent(new window.CustomEvent('change-value', { detail: 1 }));
		el.click();
		assert.deepEqual(logs, [['event', 1], 'click']);
		assert.equal(Object.hasOwn(el, 'onchange-value'), false);
		assert.equal(Object.hasOwn(el, 'onclick'), false);
		assert.equal(el.attributes.length, 0);
		// not handled by setting the IDL attribute onclick (which would neither reflect nor be an own property)
		assert.equal(el.onclick, null);
	}
});
