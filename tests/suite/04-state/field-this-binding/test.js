import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.this-binding'],
	description:
		'An arrow function stored in a field keeps the instance as this when passed as an event handler; a method passed without its receiver (onclick={todo.check}) is called with another this, while todo.clear() is called with the instance',
	kind: 'runtime',
	html: '<button>reset</button><button>clear</button><button>check</button><p>[draft]</p>',

	test({ target, assert, flushSync, logs }) {
		const [reset, clear, check] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		reset.click();
		flushSync();
		assert.equal(p.textContent, '[]');

		clear.click();
		flushSync();
		assert.equal(p.textContent, '[cleared]');

		check.click();
		flushSync();
		assert.deepEqual(logs, [false]);
	}
});
