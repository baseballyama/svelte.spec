import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.syntax'],
	description: 'The event name of an on: directive is everything after the first colon up to the first |, and may contain colons',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, logs, window }) {
		target.querySelector('button').dispatchEvent(new window.Event('my:event'));
		assert.deepEqual(logs, ['custom']);
	}
});
