import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.tracking"],
	description: "A snapshot taken in a reaction depends on every property it copies",
	kind: 'runtime',
	html: '<button>push</button><p>{"nested":{"list":[1]}}</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '{"nested":{"list":[1,2]}}');
	}
});
