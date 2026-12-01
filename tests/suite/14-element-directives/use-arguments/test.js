import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.call"],
	description: "An action is called once, with the element only when the directive has no value and with the element and the value otherwise",
	kind: 'runtime',
	html: '<button>0</button><div></div><span></span><em></em>',
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, [['DIV', 1, undefined, undefined], ['SPAN', 2, 0, undefined], ['EM', 2, undefined, undefined]]);
		target.querySelector('button').click();
		flushSync();
		assert.equal(logs.length, 3);
	}
});
