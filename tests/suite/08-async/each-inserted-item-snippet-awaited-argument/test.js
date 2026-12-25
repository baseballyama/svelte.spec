import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.insert', 'each.keyed.order', 'async.batch.new-content'],
	description: 'An item inserted into an each block whose content is only a render tag with an awaited argument is rendered at its position once the argument has settled',
	modes: ['client', 'hydrate'],
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick }) {
		await tick();
		const [add, reverse, resolve] = target.querySelectorAll('button');
		const output = target.querySelector('output');
		assert.htmlEqual(output.innerHTML, '<i>a</i>');

		add.click();
		await tick();
		reverse.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<i>a</i>');

		resolve.click();
		await tick();
		await tick();
		assert.htmlEqual(output.innerHTML, '<i>b</i><i>a</i>');
	}
});
