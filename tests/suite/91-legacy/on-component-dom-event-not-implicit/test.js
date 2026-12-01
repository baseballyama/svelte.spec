import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.component'],
	description: 'A listener on a component is not called for DOM events inside the component that it does not forward',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, []);
	}
});
