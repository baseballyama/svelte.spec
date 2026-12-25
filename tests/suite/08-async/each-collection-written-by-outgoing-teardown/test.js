import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.render', 'async.batch.commit'],
	description: "When an update swaps the branch of an if block and changes the collection of a keyed each block, and a teardown of the outgoing branch writes state that the collection derives from, the each block shows one item per element (client and hydrate only: about an update)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, tick, assert }) {
		const [button] = target.querySelectorAll('button');
		const [ul] = target.querySelectorAll('ul');
		await tick();
		assert.htmlEqual(ul.innerHTML, '<li>some</li><li>x0</li>');
		button.click();
		await tick();
		assert.htmlEqual(ul.innerHTML, '<li>some</li><li>x1</li>');
		button.click();
		await tick();
		assert.htmlEqual(ul.innerHTML, '<li>some</li><li>x2</li>');
	}
});
