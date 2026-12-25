import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.effects-deferred'],
	description: 'An $effect.pre inside a boundary that shows its pending snippet runs when it is created and when a dependency changes; an $effect next to it runs when the content is revealed (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		const [increment, resolve] = target.querySelectorAll('button');
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>loading</p>');
		assert.deepEqual(logs.splice(0), ['pre 0']);

		increment.click();
		await tick();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>loading</p>');
		assert.deepEqual(logs.splice(0), ['pre 1']);

		resolve.click();
		await tick();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>done</p>');
		assert.deepEqual(logs, ['effect 1']);
	}
});
