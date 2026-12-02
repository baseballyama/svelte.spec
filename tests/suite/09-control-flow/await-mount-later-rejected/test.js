import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.rejected-without-catch'],
	description: 'An await block without a catch clause that is created for a promise that has already rejected reports the rejection (svelte test await-no-catch-error)',
	kind: 'runtime',
	html: '<button>toggle</button>',

	async test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>failed: Test</p>');
	}
});
