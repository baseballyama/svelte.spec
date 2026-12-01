import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.legacy'],
	description: 'In legacy mode a component element is never dynamic: reassigning its (reactive) binding does not switch the component',
	kind: 'runtime',
	html: '<button>swap 0</button><p>A</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap 1</button><p>A</p>');
		assert.deepEqual(logs, ['mount A']);
	}
});
