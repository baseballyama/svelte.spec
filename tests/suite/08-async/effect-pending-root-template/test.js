import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.effect-pending.root', 'async.effect-pending.reactive', 'async.effect-pending.count'],
	description: '$effect.pending() read in the template of the root component, outside any boundary, counts the pending runs of the root content and returns to 0 when they settle',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>increment</button><button>shift</button><p>0 0</p><span>0</span>',

	async test({ assert, target, tick }) {
		await tick();
		const [increment, shift] = target.querySelectorAll('button');
		const [span] = target.querySelectorAll('span');
		assert.htmlEqual(span.innerHTML, '0');

		increment.click();
		await tick();
		assert.htmlEqual(span.innerHTML, '2');

		shift.click();
		await tick();
		assert.htmlEqual(span.innerHTML, '1');

		shift.click();
		await tick();
		assert.htmlEqual(span.innerHTML, '0');
		assert.htmlEqual(target.querySelector('p').innerHTML, '1 1');
	}
});
