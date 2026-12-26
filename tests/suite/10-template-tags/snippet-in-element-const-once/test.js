import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.lazy'],
	description: 'The initializer of a const tag is evaluated once per change of its dependencies when an element of the same fragment contains a snippet block that reads it (expected failure: the reference evaluates it a second time for the element)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<b>1</b><div><i>1</i></div><button>x</button>',

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs.splice(0), [1]);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<b>2</b><div><i>2</i></div><button>x</button>');
		assert.deepEqual(logs, [2]);
	}
});
