import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.root-listener-order', 'event.delegate.managed-boundary'],
	description: 'A managed listener on the mount target and a native listener added after it both run after the delegated handlers of the nodes inside the mount target',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	async test({ target, assert, logs }) {
		const { on } = await import('svelte/events');
		const off = on(target, 'click', () => console.log('managed'));
		const listener = () => console.log('native');
		target.addEventListener('click', listener);
		try {
			target.querySelector('button').click();
			assert.deepEqual(logs, ['button', 'outer', 'managed', 'native']);
		} finally {
			off();
			target.removeEventListener('click', listener);
		}
	}
});
