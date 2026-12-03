import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.call', 'use.name.member', 'use.server'],
	description: 'An abrupt completion while evaluating the action reference (a property access on undefined without ?.), while evaluating the parameter expression (the action is then not called), or thrown by the action is an error of the effect that applies the action, which an error boundary handles; server rendering evaluates neither and renders the elements',
	kind: 'runtime',
	ssrHtml: '<div></div><div></div><div></div>',
	test({ target, assert, logs }) {
		assert.htmlEqual(target.innerHTML, '<p>failed</p><p>failed</p><p>failed</p>');
		assert.deepEqual(logs, ['TypeError', 'RangeError', 'EvalError']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
