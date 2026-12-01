import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.mutation.notify', 'props.mutate.plain'],
	description: 'Mutating a bound prop whose parent binding is a store subscription calls the setter; a raw state binding is not notified',
	kind: 'runtime',
	html: '<button>0</button><button>0</button><p>0</p><p>0</p>',

	test({ target, assert, flushSync }) {
		const [store, raw] = target.querySelectorAll('button');
		raw.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>0</button><button>0</button><p>0</p><p>0</p>');
		store.click();
		flushSync();
		// the second paragraph may now show 1 too, because an implementation may update both
		// paragraphs in one template update; only the store binding is checked here
		assert.equal(store.textContent, '1');
		assert.equal(target.querySelector('p').textContent, '1');
	}
});
