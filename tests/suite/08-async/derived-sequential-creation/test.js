import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.sequential', 'async.derived.independent'],
	description: 'Async deriveds declared in sequence are created one after the other, but afterwards are re-evaluated independently (client only: the server does not re-evaluate)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: '<button>shift</button><button>both</button><p>loading</p>',

	async test({ assert, target, tick, flushSync, logs }) {
		const [shift, both] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['start a 1']);

		shift.click();
		await tick();
		assert.deepEqual(logs, ['start a 1', 'start b 1']);
		assert.htmlEqual(target.innerHTML, '<button>shift</button><button>both</button><p>loading</p>');

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>shift</button><button>both</button><p>1 1</p>');

		both.click();
		flushSync();
		assert.deepEqual(logs, ['start a 1', 'start b 1', 'start a 2', 'start b 2']);

		shift.click();
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>shift</button><button>both</button><p>2 2</p>');
	}
});
