import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.each-item-mutation'],
	description: 'An assignment or update expression whose target is a member of an each item evaluates to its ECMAScript value when the collection reads a store subscription',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },
	html: '<button>1</button>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>9</button>');
		assert.deepEqual(logs, [5, 7, 7, 9]);
	}
});
