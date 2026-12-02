import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.call', 'use.destroy'],
	description: 'When an element is removed and created again, destroy is called for the old element and the action is called again for the new one',
	kind: 'runtime',
	html: '<button>toggle</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		const button = target.querySelector('button');
		const first = target.querySelector('div');
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.notEqual(target.querySelector('div'), first);
		assert.deepEqual(logs, [['called', 1, true], ['destroy', 1], ['called', 2, true]]);
	}
});
