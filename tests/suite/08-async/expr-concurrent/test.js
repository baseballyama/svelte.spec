import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.concurrent'],
	description: 'Independent await expressions in the template are evaluated without waiting for each other (client only: the server renders the pending snippet instead of the content)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: '<button>shift</button><p>loading</p>',

	async test({ assert, target, tick, logs }) {
		const [shift] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['start one', 'start two']);

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>shift</button><p>loading</p>');

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>shift</button><p>one</p><p>two</p>');
	}
});
