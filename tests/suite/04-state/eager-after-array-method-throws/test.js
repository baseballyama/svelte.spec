import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.eager.pending'],
	description: 'In development mode, after a mutating method of a state array threw, $state.eager still shows a pending change (client only: the test clicks buttons and depends on async work)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { dev: true, experimental: { async: true } },

	async test({ target, assert, tick }) {
		await tick();
		const [sort, increment] = target.querySelectorAll('button');
		sort.click();
		increment.click();
		await tick();
		assert.equal(target.querySelector('p').textContent, '1');
		assert.equal(target.querySelector('output').textContent, '0');
	}
});
