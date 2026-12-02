import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.delete", "state.array.non-mutating"],
	description: "Deleting an element of an array state proxy leaves a hole: the length is unchanged and readers of the element update",
	kind: 'runtime',
	html: '<button>delete</button><p>3 b true 0,1,2</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '3 undefined false 0,2');
	}
});
