import { defineTest } from '#harness';

const first = Promise.withResolvers();
const second = Promise.withResolvers();

export default defineTest({
	spec: ['async.pending.initial'],
	description: 'A component in a boundary gets a prop that is declared after a top-level await, and has async work of its own: when the await has settled, only the pending snippet is shown until the work of the component has settled (client only: the server does not wait for the content of such a boundary)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	props: { first, second },

	async test({ assert, target, tick }) {
		await tick();
		first.resolve();
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, 'pending');

		second.resolve('done');
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>content 1 done</p>');
	}
});
