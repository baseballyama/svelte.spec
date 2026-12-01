import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.current'],
	description: 'Reading a prop returns the value currently passed by the parent, even before the update is flushed (no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		assert.deepEqual(logs, ['b']);
	}
});
