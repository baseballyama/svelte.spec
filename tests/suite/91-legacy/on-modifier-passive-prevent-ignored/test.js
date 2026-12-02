import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.passive'],
	description: 'preventDefault() called in a passive listener has no effect',
	kind: 'runtime',
	compileOptions: { runes: false },
	modes: ['client', 'hydrate'],
	test({ target, assert, window }) {
		const event = new window.WheelEvent('wheel', { cancelable: true });
		target.querySelector('div').dispatchEvent(event);
		assert.equal(event.defaultPrevented, false);
	}
});
