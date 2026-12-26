import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.special.parent-first', 'event.managed.pointer-timing'],
	description:
		'For a wheel event, whose listeners may be added with a delay, the window listener of the parent still runs before that of the child (no server mode: nothing is dispatched there)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ assert, logs, window }) {
		await Promise.resolve();
		await Promise.resolve();
		window.dispatchEvent(new window.Event('wheel'));
		assert.deepEqual(logs, ['parent', 'child']);
	}
});
