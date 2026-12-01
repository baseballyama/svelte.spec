import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.static'],
	description: 'A component element whose name is a plain (non-state) let binding is evaluated once: a later assignment does not switch the component',
	kind: 'runtime',
	warnings: ['non_reactive_update'],
	html: '<button>swap 0</button><p>A</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap 1</button><p>A</p>');
		assert.deepEqual(logs, ['mount A']);
	}
});
