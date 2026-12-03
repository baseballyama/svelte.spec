import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.element', 'legacy.on.forward', 'legacy.dispatcher.dispatch'],
	description: 'The handler of an on: directive on an element, a listener of a forwarded event and a listener of a dispatched component event are each called with the event as their only argument (client and hydrate only: events are not dispatched in server rendering)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		for (const cls of ['el', 'inl', 'fwd', 'disp']) target.querySelector('.' + cls).click();
		assert.deepEqual(logs, [
			['element', 1, 'click'],
			['inline', 1, 'click'],
			['forwarded', 1, 'click'],
			['dispatcher', 1, 'custom']
		]);
	}
});
