import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.each-item-mutation'],
	description: 'When the store name in the collection expression holds null, a write to a member of an item is performed and no store is set',
	kind: 'runtime',
	html: '<button>1</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button>');
	}
});
