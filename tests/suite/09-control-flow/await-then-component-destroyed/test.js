import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.fulfilled', 'await.pending', 'await.non-thenable', 'await.then-update'],
	description: 'A component in the then branch is destroyed when the pending branch replaces it, and created again when the then branch is selected again; a new then value updates it in place (svelte test await-with-components)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>pending</button><button>value</button><output><i>pending</i></output>',

	async test({ target, assert, flushSync, logs }) {
		const [pending, value] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<b>1</b>');
		assert.deepEqual(logs, ['mount']);

		pending.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<i>pending</i>');
		assert.deepEqual(logs, ['mount', 'destroy']);

		value.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<b>2</b>');
		assert.deepEqual(logs, ['mount', 'destroy', 'mount']);
	}
});
