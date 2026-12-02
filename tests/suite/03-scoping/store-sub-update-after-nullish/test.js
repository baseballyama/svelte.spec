import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.nullish', 'store.sub.store-change', 'store.sub.update-expression'],
	description: 'An event handler that updates $store works after the binding changes from undefined to a store',
	kind: 'runtime',
	html: '<button>set new store</button><button>incr</button><pre></pre>',

	test({ target, assert, flushSync }) {
		const [b1, b2] = target.querySelectorAll('button');
		b1.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>set new store</button><button>incr</button><pre>0</pre>');
		b2.click();
		b2.click();
		b2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>set new store</button><button>incr</button><pre>3</pre>');
	}
});
