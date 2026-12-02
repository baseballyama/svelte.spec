import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.fulfilled', 'await.pending'],
	description: 'State set by the promise before it fulfils is visible in the then branch when it is rendered (svelte test await-set-simultaneous)',
	kind: 'runtime',
	html: '<button>go</button>',

	async test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button><p>wait</p>');
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(target.innerHTML, '<button>go</button><p>answer 42</p>');
	}
});
