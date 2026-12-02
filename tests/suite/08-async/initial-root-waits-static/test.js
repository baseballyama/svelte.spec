import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.initial.root-waits'],
	description: 'Without a pending snippet, nothing of the root fragment, including static elements before and after the await, is inserted until the work settles (client only: the server waits)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: '',

	async test({ assert, target, tick, instance }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '');
		instance.resolve('x');
		await tick();
		assert.htmlEqual(target.innerHTML, '<h1>static</h1><p>x</p><footer>end</footer>');
	}
});
