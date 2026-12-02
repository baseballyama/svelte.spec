import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.legacy', 'attach.component.spread', 'attach.component.update'],
	description: 'An attach tag on a component in a legacy-mode component is applied to the element the child spreads its props onto, and replaced when the expression changes',
	kind: 'runtime',
	html: '<button>change</button><span>child</span>',
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, [['attach', 'a', 'SPAN']]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['attach', 'a', 'SPAN'], ['cleanup', 'a'], ['attach', 'b', 'SPAN']]);
	}
});
