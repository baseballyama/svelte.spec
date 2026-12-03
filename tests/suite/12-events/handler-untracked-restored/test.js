import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.untracked'],
	description:
		'After a delegated handler (click) and a managed handler (ping) invoked synchronously inside an effect have returned, the effect still tracks the signals it reads afterwards: changing that signal re-runs the effect, while changing the signal the handlers read does not. The same holds for a derived that dispatches an event before reading its dependency.',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>x</button><p></p><button>other</button><button>count</button><output>0</output>',
	test({ target, assert, logs, flushSync }) {
		const [output] = target.querySelectorAll('output');
		const [, other, count] = target.querySelectorAll('button');
		assert.deepEqual(logs, [['click', 0], ['ping', 0], ['effect', 0]]);
		logs.length = 0;

		other.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '10');
		assert.deepEqual(logs.filter((l) => l[0] === 'effect'), [['effect', 1]]);
		assert.ok(logs.some((l) => l[0] === 'ping'), 'the derived dispatched ping when it was recomputed');
		logs.length = 0;

		count.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '10');
		assert.deepEqual(logs, []);
	}
});
