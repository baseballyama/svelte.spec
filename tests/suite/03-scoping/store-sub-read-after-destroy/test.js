import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.destroyed'],
	description: 'After a component instance is destroyed and its subscriptions removed, a store subscription evaluated by one of its functions returns the current value of the store (StoreGet step 4), including a value set after the destruction, and an assignment to it still calls set. Server mode is omitted because nothing is destroyed there',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },
	html: '<button>hide</button><button>after</button><p>0</p>',

	test({ target, assert, logs, flushSync }) {
		const [hide, after] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><button>after</button>');
		after.click();
		flushSync();
		assert.deepEqual(logs, [['set', 5], ['read', 5], ['set', 7], ['get', 7, 'read', 7]]);
	}
});
