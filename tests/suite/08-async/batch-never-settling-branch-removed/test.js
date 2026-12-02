import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.new-content', 'async.pending.destroyed-work', 'async.batch.supersede'],
	description: 'An update whose new branch awaits a promise that never settles is never shown; a later update that removes that branch again is committed, and the DOM goes directly to its state',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>increment</button><output><p>loading</p></output>',
	ssrHtml: '<button>increment</button><output><p>loading</p></output>',

	async test({ assert, target, tick }) {
		await tick();
		const [increment] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '<p>0</p>');

		increment.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>0</p>');

		increment.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>2</p>');

		increment.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>2</p>');

		increment.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>4</p>');
	}
});
