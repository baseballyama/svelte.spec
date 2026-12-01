import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.unsubscribe-destroy', 'store.sub.lifetime'],
	description: 'Destroying the block that read a store subscription does not unsubscribe; destroying the component does. Server mode is omitted because nothing is destroyed there',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>destroy</button><button>toggle</button><p>1</p>',

	test({ target, assert, logs, flushSync }) {
		const [destroy, toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		toggle.click();
		flushSync();
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['s: subscribe']);
		destroy.click();
		flushSync();
		assert.deepEqual(logs, ['s: subscribe', 's: unsubscribe']);
	}
});
