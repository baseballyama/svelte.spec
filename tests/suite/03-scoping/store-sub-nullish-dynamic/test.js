import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.nullish', 'store.sub.store-change'],
	description: 'A store subscription follows its binding from undefined to a store, back to undefined (unsubscribing) and to another store',
	kind: 'runtime',
	html: '<button>foo</button><button>none</button><button>bar</button><p>undefined</p>',

	test({ target, assert, flushSync, logs }) {
		const [foo, none, bar] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		foo.click();
		flushSync();
		assert.equal(p.textContent, 'foo');
		none.click();
		flushSync();
		assert.equal(p.textContent, 'undefined');
		assert.deepEqual(logs, ['foo: subscribe', 'foo: unsubscribe']);
		bar.click();
		flushSync();
		assert.equal(p.textContent, 'bar');
		assert.deepEqual(logs, ['foo: subscribe', 'foo: unsubscribe', 'bar: subscribe']);
	}
});
