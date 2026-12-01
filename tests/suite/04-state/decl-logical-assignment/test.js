import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.write", "state.decl.logical-assignment", "state.decl.assignment-value"],
	description: "||=, &&= and ??= on state variables assign as in ECMAScript, update the template, and evaluate to the stored value (the proxy for an object)",
	kind: 'runtime',
	html: '<button>run</button><p>0 1 </p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>5 0 9 1</p>');
		assert.deepEqual(logs, [
			[5, 7, 9],
			[5, 0, 9],
			[false, false, 1]
		]);
	}
});
