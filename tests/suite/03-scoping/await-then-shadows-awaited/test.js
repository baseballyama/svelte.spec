import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.await', 'scope.shadowing'],
	description: 'A {:then} value named like the awaited binding shadows it in the then branch only; the awaited expression sees the outer binding',
	kind: 'runtime',
	html: '<div>Loading...</div>',

	async test({ assert, target, tick }) {
		await Promise.resolve();
		await tick();
		assert.htmlEqual(target.innerHTML, '<div>10</div>');
	}
});
