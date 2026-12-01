import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.reactive'],
	description: 'A component element whose name is a $derived binding follows its value',
	kind: 'runtime',
	html: '<button>swap</button><p>A</p>',

	test({ target, assert, flushSync, logs }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><p>B</p>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><p>A</p>');
		assert.deepEqual(logs, ['mount A', 'destroy A', 'mount B', 'destroy B', 'mount A']);
	}
});
