import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.call', 'use.order.tree'],
	description: 'An action on an element inside a snippet is applied to each element the snippet renders, with the argument of that render',
	kind: 'runtime',
	html: '<p><span>a</span></p><div><span>b</span></div>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [['called', 'P', 'a'], ['called', 'DIV', 'b']]);
	}
});
