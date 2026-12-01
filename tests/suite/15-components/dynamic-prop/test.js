import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.reactive'],
	description: 'A component element whose name is a prop follows the value of the prop',
	kind: 'runtime',
	html: '<button>swap</button><p>A</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><p>B</p>');
		assert.deepEqual(logs, ['mount A', 'destroy A', 'mount B']);
	}
});
