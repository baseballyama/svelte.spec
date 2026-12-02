import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.await'],
	description: 'A {:catch} name does not shadow the outer binding in the then branch',
	kind: 'runtime',
	props: { thePromise: Promise.resolve('abc'), error: 'outer' },
	ssrHtml: '<div>error: outer</div>',

	async test({ assert, target, tick }) {
		await Promise.resolve();
		await tick();
		assert.htmlEqual(target.innerHTML, '<div>error: outer After Resolve: outer</div>');
	}
});
