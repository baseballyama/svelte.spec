import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.batch.wait', 'async.pending.not-for-updates'],
	description: 'A keyed each block whose expression awaits keeps its items while a new promise is pending, and shows the new items once it resolves (development mode)',
	kind: 'runtime',
	compileOptions: { experimental: { async: true }, dev: true },
	html: '<button>reset</button><button>one</button><button>two</button><p>pending</p>',

	async test({ assert, target, tick }) {
		const [reset, one, two] = target.querySelectorAll('button');
		one.click();
		await tick();
		const [div] = target.querySelectorAll('div');
		assert.htmlEqual(div.innerHTML, '<p>a</p><p>b</p><p>c</p>');

		reset.click();
		await tick();
		assert.htmlEqual(div.innerHTML, '<p>a</p><p>b</p><p>c</p>');

		two.click();
		await tick();
		assert.htmlEqual(div.innerHTML, '<p>d</p><p>e</p><p>f</p><p>g</p>');
	}
});
