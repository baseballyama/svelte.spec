import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.wait', 'async.batch.atomic', 'async.pending.not-for-updates', 'async.batch.new-content'],
	description: 'When an update creates new content that contains an async expression (an {#if} branch), the old branch and the other changes of the update stay as they were, without the pending snippet, until the new content is ready; then all of them appear together',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>toggle</button><button>shift</button><output><span>0</span><p>old</p></output>',
	ssrHtml: '<button>toggle</button><button>shift</button><output><span>0</span><p>loading</p></output>',

	async test({ assert, target, tick }) {
		const [toggle, shift] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		toggle.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<span>0</span><p>old</p>');

		shift.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<span>1</span><p>new x</p>');
	}
});
