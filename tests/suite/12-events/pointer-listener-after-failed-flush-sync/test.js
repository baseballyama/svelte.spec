import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.managed.pointer-timing'],
	description:
		'A wheel listener requested in a flushSync callback that throws is added at the next microtask checkpoint, and so is one that is requested afterwards (client mode only: the listeners are on a detached node)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,

	async test({ assert, instance, logs, window }) {
		const node = instance.get();
		assert.throws(() => instance.first(), /expected/);
		await Promise.resolve();
		await Promise.resolve();
		node.dispatchEvent(new window.Event('wheel'));
		assert.deepEqual(logs, ['first']);
		logs.length = 0;

		instance.second();
		await Promise.resolve();
		await Promise.resolve();
		node.dispatchEvent(new window.Event('wheel'));
		assert.deepEqual(logs, ['first', 'second']);
	}
});
