import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.reactive'],
	description: 'A component element whose name is an each block item follows the value of the item',
	kind: 'runtime',
	html: '<button>swap</button><p>A</p><p>A</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><p>A</p><p>B</p>');
		assert.deepEqual(logs, ['mount A', 'mount A', 'destroy A', 'mount B']);
	}
});
