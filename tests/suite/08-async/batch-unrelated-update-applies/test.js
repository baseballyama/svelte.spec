import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.independent'],
	description: 'While one update waits for async work, a later update that does not depend on that work is applied and its effects run',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>a</button><button>b</button><button>shift</button><p>1 1</p><span>1</span>',

	async test({ assert, target, tick, flushSync, logs }) {
		await tick();
		const [a, b, shift] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const [span] = target.querySelectorAll('span');

		a.click();
		flushSync();
		b.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '1 1');
		assert.htmlEqual(span.innerHTML, '2');
		assert.deepEqual(logs, ['b 1', 'b 2']);

		shift.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '2 2');
		assert.htmlEqual(span.innerHTML, '2');
		assert.deepEqual(logs, ['b 1', 'b 2']);
	}
});
