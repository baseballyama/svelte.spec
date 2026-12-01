import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item', 'legacy.state.each-item-transitive'],
	description: 'Mutating an item of an each block whose collection is an implicitly declared reactive binding also invalidates the dependencies of the statement that assigns it',
	kind: 'runtime',
	html: '<button>1</button>',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button>');
		assert.deepEqual(logs, [['items', 1], ['items', 2]]);
	}
});
