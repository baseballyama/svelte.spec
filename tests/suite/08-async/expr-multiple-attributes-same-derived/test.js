import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.ssr.await-render'],
	description: 'Several attributes of one element that await the same promise held by a synchronous derived are all rendered with its fulfilled value (development mode)',
	kind: 'runtime',
	compileOptions: { experimental: { async: true }, dev: true },
	ssrHtml: '<img alt="test" src="a.png" />',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<img alt="test" src="a.png" />');
	}
});
