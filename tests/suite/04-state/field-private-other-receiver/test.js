import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.private-receiver"],
	description: "other.#count on another instance reads and writes that instance's private state field reactively",
	kind: 'runtime',
	html: '<button>bump</button><p>0 0</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '0 1');
	}
});
