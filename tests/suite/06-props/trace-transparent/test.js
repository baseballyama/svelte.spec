import { defineTest } from '#harness';

const own = (logs) => logs.filter((entry) => typeof entry === 'string' && entry.startsWith('body'));

export default defineTest({
	spec: ['inspect.trace.transparent'],
	description: 'In development mode, a traced function returns its value and performs its side effects as without $inspect.trace',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>2</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>4</button>');
		assert.deepEqual(own(logs), ['body 1', 'body 2']);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(own(logs), ['body 1']);
	}
});
