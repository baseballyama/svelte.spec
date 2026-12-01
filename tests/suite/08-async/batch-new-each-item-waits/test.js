import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.new-content'],
	description: 'When an update adds an {#each} item whose content contains an async expression, the item and the other changes of the update appear together once the expression has settled',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>add</button><button>shift</button><output><span>1</span><p>a</p></output>',

	async test({ assert, target, tick }) {
		await tick();
		const [add, shift] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '<span>1</span><p>a</p>');

		add.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<span>1</span><p>a</p>');

		shift.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<span>2</span><p>a</p><p>b</p>');
	}
});
