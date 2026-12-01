import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.fork-deferred'],
	description: 'An error that reaches a boundary while a fork is being computed is handled only when the fork is committed, never when it is discarded (async mode; client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	async test({ target, assert, tick, logs }) {
		const [fork, settle, discard, commit] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		await tick();
		assert.htmlEqual(output.innerHTML, '<p>loading</p>');

		fork.click();
		settle.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>loading</p>');
		assert.deepEqual(logs, []);

		discard.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>loading</p>');
		assert.deepEqual(logs, []);

		fork.click();
		settle.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>loading</p>');
		assert.deepEqual(logs, []);

		commit.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>failed: then</p>');
		assert.deepEqual(logs, ['onerror then']);
	}
});
