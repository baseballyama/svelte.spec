import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.teardown-media'],
	description: 'The listeners of an audio element in an each block are removed when its item is removed; the remaining element still receives events',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window, instance, flushSync }) {
		const a = instance.get('a');
		const b = instance.get('b');
		target.querySelector('button').click();
		flushSync();
		a.dispatchEvent(new window.Event('play'));
		b.dispatchEvent(new window.Event('play'));
		assert.deepEqual(logs, [['play', 'b']]);
	}
});
