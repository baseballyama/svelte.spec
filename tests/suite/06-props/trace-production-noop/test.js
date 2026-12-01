import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.production', 'inspect.trace.transparent'],
	description: 'In production mode, $inspect.trace evaluates nothing and the function behaves as without it',
	kind: 'runtime',
	html: '<button>2</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>4</button>');
		assert.deepEqual(logs, []);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
