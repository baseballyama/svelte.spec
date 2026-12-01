import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.hydrate.resolved'],
	description: 'Hydrating server-rendered async content keeps the server DOM and produces no hydration mismatch',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const p = target.querySelector('p');
		await tick();
		assert.htmlEqual(target.innerHTML, '<h1>title</h1><p>hello</p>');
		assert.equal(target.querySelector('p'), p);
	}
});
