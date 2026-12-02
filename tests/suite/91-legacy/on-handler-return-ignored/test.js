import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.element'],
	description: 'The return value of an on: handler is ignored: returning false does not prevent the default action',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, window }) {
		const event = new window.MouseEvent('click', { bubbles: true, cancelable: true });
		target.querySelector('a').dispatchEvent(event);
		assert.equal(event.defaultPrevented, false);
	}
});
