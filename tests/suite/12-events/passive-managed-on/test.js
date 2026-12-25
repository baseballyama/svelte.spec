import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.passive', 'event.spread.passive', 'event.delegate.managed-boundary'],
	description: 'A delegated touchstart handler that a listener added with on() runs first runs under the options of that listener, so preventDefault() has an effect unless that listener is passive; without such a listener it is run by a passive listener. Client modes only: events are not dispatched on the server',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],

	async test({ target, assert, window, tick }) {
		await tick();
		const prevented = [...target.querySelectorAll('p')].map((p) => {
			const event = new window.Event('touchstart', { bubbles: true, cancelable: true });
			p.dispatchEvent(event);
			return event.defaultPrevented;
		});
		assert.deepEqual(prevented, [true, true, false, false]);
	}
});
