import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.insert', 'each.keyed.order', 'async.batch.new-content'],
	description: 'An item inserted into an each block whose content is only a component with an awaited prop is rendered at its position once the prop has settled',
	modes: ['client', 'hydrate'],
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick }) {
		await tick();
		const [add, reverse, resolve] = target.querySelectorAll('button');
		const output = target.querySelector('output');
		assert.htmlEqual(output.innerHTML, '<b>a</b>');

		add.click();
		await tick();
		reverse.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<b>a</b>');

		resolve.click();
		await tick();
		await tick();
		assert.htmlEqual(output.innerHTML, '<b>b</b><b>a</b>');
	}
});
