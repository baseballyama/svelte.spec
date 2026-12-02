import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.destroyed', 'async.pending.destroyed-work'],
	description: 'When the effect of a pending async expression is destroyed and its promise later rejects, the rejection is ignored: no failed snippet, no uncaught error',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>hide</button><button>reject</button><output><p>pending</p></output>',

	async test({ assert, target, tick }) {
		const [hide, reject] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		hide.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>hidden</p>');

		reject.click();
		await tick();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>hidden</p>');
	}
});
