import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.ssr.await-render'],
	description: 'An async const tag in the implicit children snippet of a component, in a snippet and in a boundary without a pending snippet is awaited before the content is rendered',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<p>1</p><div>snippet</div><div>boundary</div>',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>1</p><div>snippet</div><div>boundary</div>');
	}
});
