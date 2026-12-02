import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.new-content', 'async.derived.value'],
	description: 'A component with an async derived created by an update is shown with the value of the derived once it resolves, without the pending snippet',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>show</button>',
	ssrHtml: '<button>show</button><p>pending</p>',

	async test({ assert, target, tick }) {
		target.querySelector('button')?.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>show</button><p>1</p>');
	}
});
