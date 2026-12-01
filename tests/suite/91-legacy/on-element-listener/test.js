import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.element'],
	description: 'An on: directive on an element adds a listener that is called with the event and the element as this',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>x</button>',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [['click', 'BUTTON', true]]);
	}
});
