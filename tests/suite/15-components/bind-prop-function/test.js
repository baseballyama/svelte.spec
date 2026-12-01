import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.function'],
	description: 'A function binding on a component reads the prop through the getter and passes the assigned value to the setter',
	kind: 'runtime',
	html: '<button>child 10</button><p>5</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['set', 11]]);
		assert.htmlEqual(target.innerHTML, '<button>child 11</button><p>5.5</p>');
	}
});
