import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.declared-store', 'store.sub.assign'],
	description: 'A store name declared by destructuring a $derived is a store subscription that can be read and assigned',
	kind: 'runtime',
	html: '<button>false</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>true</button>');
	}
});
