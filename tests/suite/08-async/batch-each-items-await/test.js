import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.new-content', 'async.batch.atomic', 'async.pending.initial'],
	description: 'When the items of an each block are replaced and each item awaits, the old items stay until every item of the update has settled, including the item that is added',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>step 1</button><button>step 2</button><button>step 3</button><output><p>pending</p></output>',

	async test({ assert, target, tick }) {
		const [step1, step2, step3] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		step1.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>a</p><p>b</p><p>c</p>');

		step2.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>a</p><p>b</p><p>c</p>');

		step3.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>b</p><p>c</p><p>d</p><p>e</p>');
	}
});
