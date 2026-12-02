import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.derived.in-step', 'async.derived.rerun', 'async.batch.effects', 'async.batch.independent'],
	description: 'An async derived created by a module function called from a script step updates when its dependencies change; effects that depend on it wait for the batch, while content outside the boundary that does not depend on the pending work is updated at once',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: '<button>reset</button><button>a</button><button>b</button><button>increment</button><p>pending</p>',

	async test({ assert, target, tick, logs }) {
		const [reset, a, b, increment] = target.querySelectorAll('button');
		const head = '<button>reset</button><button>a</button><button>b</button><button>increment</button>';

		a.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<p>42</p>');

		increment.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<p>84</p>');

		reset.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<p>84</p>');

		b.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<p>86</p>');

		assert.deepEqual(logs, [
			'outside boundary 1',
			'$effect.pre 42 1',
			'template 42 1',
			'$effect 42 1',
			'$effect.pre 84 2',
			'template 84 2',
			'outside boundary 2',
			'$effect 84 2',
			'$effect.pre 86 2',
			'template 86 2',
			'$effect 86 2'
		]);
	}
});
