import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.each-item-mutation'],
	description: 'A write to a member of an each item completes when the store subscription of the collection expression has not been evaluated',
	kind: 'runtime',
	html: '<button>1</button>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button>');
		assert.deepEqual(logs, ['after']);
	}
});
