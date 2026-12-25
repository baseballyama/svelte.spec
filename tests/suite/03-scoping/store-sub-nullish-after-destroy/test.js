import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.nullish', 'store.sub.destroyed'],
	description: 'A store subscription whose store is null evaluates to undefined also after the component has been destroyed. Server mode is omitted because nothing is destroyed there',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>hide</button><button>read</button><p>3</p>',

	test({ target, assert, logs, flushSync }) {
		const [hide, read] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		read.click();
		assert.deepEqual(logs, [3, undefined]);
	}
});
