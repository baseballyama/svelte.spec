import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.component', 'legacy.dispatcher.result'],
	description: 'A null or undefined handler of an on: directive on a component is ignored when the child dispatches (ported from runtime-legacy/component-events-nullish)',
	kind: 'runtime',
	test({ target, assert, logs }) {
		for (const button of target.querySelectorAll('button')) button.click();
		assert.deepEqual(logs, [['result', true], ['result', true]]);
	}
});
