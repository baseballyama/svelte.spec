import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.fromstore.reactive', 'lib.store.tostore.update', 'lib.reactivity.subscriber.update'],
	description: 'fromStore, toStore and createSubscriber work in the template of a legacy-mode component (server: get(store) and the values at creation are rendered)',
	kind: 'runtime',
	html: '<p>1 10 0</p><button>inc</button><button>ext</button>',

	test({ target, assert, flushSync }) {
		const [inc, ext] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		inc.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '2 20 0');
		ext.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '2 20 1');
	}
});
