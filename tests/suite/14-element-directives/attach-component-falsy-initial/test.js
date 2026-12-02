import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.component.update', 'attach.falsy'],
	description: 'An attach tag on a component whose expression is initially falsy applies nothing and throws nothing; when it becomes a function it is applied, and when it becomes falsy again it is cleaned up',
	kind: 'runtime',
	html: '<button>toggle</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, []);
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.deepEqual(logs, [['up', 'DIV']]);
		button.click();
		flushSync();
		assert.deepEqual(logs, [['up', 'DIV'], 'down']);
	}
});
