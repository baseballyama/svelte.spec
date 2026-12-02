import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.wait', 'async.batch.overlap', 'async.batch.atomic'],
	description: 'Synchronous content nested in a block keeps its value while an update of the same state waits for an async expression; two updates flushed separately are committed one after the other as their runs settle',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>shift</button><p>loading</p>',

	async test({ assert, target, tick, flushSync }) {
		target.querySelector('button')?.click();
		await tick();
		const [shift, plus] = target.querySelectorAll('button');
		assert.htmlEqual(target.innerHTML, '<button>shift</button><button>+</button><p>A</p><p>a</p>');

		plus.click();
		flushSync();
		plus.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>shift</button><button>+</button><p>A</p><p>a</p>');

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>shift</button><button>+</button><p>AA</p><p>aa</p>');

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>shift</button><button>+</button><p>AAA</p><p>aaa</p>');
	}
});
