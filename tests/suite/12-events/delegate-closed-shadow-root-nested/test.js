import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.path-order', 'event.delegate.nested-roots'],
	description: 'A single composed click inside an application that is mounted in a closed shadow root whose host belongs to another application runs each delegated handler once (expected failure: the reference runs the handler of the host twice; client only: the test mounts a second application)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	test({ assert, logs, window, instance, flushSync }) {
		flushSync();
		instance.getButton().dispatchEvent(new window.MouseEvent('click', { bubbles: true, composed: true }));
		assert.deepEqual(logs, ['inner', 'host', 'outer']);
	}
});
