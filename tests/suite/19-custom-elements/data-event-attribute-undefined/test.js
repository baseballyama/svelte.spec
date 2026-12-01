import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.event-attribute'],
	description:
		'An event attribute of a custom element that is not defined adds a listener; its function value is neither assigned as a property nor set as an attribute',
	kind: 'runtime',
	html: '<ce-t-data-event-attr-undefined></ce-t-data-event-attr-undefined><output>0</output>',

	async test({ assert, flushSync, target, window }) {
		const el = target.querySelector('ce-t-data-event-attr-undefined');
		const [output] = target.querySelectorAll('output');
		el.dispatchEvent(new window.Event('bar'));
		flushSync();
		assert.equal(output.textContent, '1');
		assert.equal(Object.hasOwn(el, 'onbar'), false);
		assert.equal('onbar' in el, false);
		assert.equal(el.attributes.length, 0);
	}
});
