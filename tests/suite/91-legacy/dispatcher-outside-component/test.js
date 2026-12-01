import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.outside'],
	description: 'createEventDispatcher called outside component initialization throws lifecycle_outside_component',
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'lifecycle_outside_component',
	test({ target }) {
		target.querySelector('button').click();
	}
});
