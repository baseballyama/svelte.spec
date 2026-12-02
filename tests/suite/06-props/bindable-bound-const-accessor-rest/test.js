import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bound.write', 'props.rest.contents'],
	description: 'A bindable prop bound to an accessor of an object created by a const tag, and passed on to an element binding, writes back to the parent; the other props reach the element through the rest object (ported from runtime-runes/bind-state-property)',
	kind: 'runtime',
	html: '<input type="checkbox"><p>false</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('input').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<input type="checkbox"><p>true</p>');
	}
});
