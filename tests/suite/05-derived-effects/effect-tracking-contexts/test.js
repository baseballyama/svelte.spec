import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.tracking"],
	description: "$effect.tracking() is true inside effects, $effect.pre, the template and deriveds read by them; false in script top level, event handlers, untrack, teardown functions and $effect.root callbacks",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><output>true true</output>',
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [
			['script', false],
			['pre', true],
			['root', false],
			['effect', true],
			['untrack', false],
			['handler', false],
			['teardown', false],
			['effect', true],
			['untrack', false]
		]);
	}
});
