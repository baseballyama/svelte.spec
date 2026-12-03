import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.custom-element"],
	description: "Event attributes of custom elements add listeners and are not set as properties (including the onclick IDL attribute) or attributes",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<x-widget></x-widget>',
	test({ target, assert, logs, window }) {
		const el = target.querySelector('x-widget');
		el.dispatchEvent(new window.CustomEvent('change-value', { detail: 1 }));
		el.click();
		assert.deepEqual(logs, [['event', 1], 'click']);
		assert.equal('onchange-value' in el, false);
		assert.equal(el.attributes.length, 0);
		// not handled by setting the IDL attribute onclick (which would neither reflect nor be an own property)
		assert.equal(el.onclick, null);
	}
});
