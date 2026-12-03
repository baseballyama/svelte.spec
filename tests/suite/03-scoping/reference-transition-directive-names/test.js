import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.resolution', 'scope.shadowing'],
	description: 'The name of a transition:, in: and out: directive is a reference resolved through template scopes: inside the each block it denotes the context binding. Server mode is omitted because transitions do not run there',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, logs }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		raf.tick(1);
		assert.deepEqual([...logs].sort(), ['inner i', 'inner t']);
		logs.length = 0;
		button.click();
		flushSync();
		raf.tick(2);
		assert.deepEqual([...logs].sort(), ['inner o', 'inner t']);
	}
});
