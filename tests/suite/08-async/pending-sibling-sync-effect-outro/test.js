import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.destroyed-work', 'async.pending.effects-deferred'],
	description: 'When the only pending work of a boundary is removed together with a branch that has a transition, the boundary shows its content and runs its deferred effects, although the promise never settles',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>hide</button><p>pending</p>',

	async test({ assert, target, tick, raf, logs }) {
		await tick();
		const [hide] = target.querySelectorAll('button');
		assert.deepEqual(logs, []);
		hide.click();
		await tick();
		raf.tick(110);
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><p>sibling</p>');
		assert.deepEqual(logs, ['effect ran']);
	}
});
