import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.array.length"],
	description: "Assigning an index beyond the length extends the length and re-runs readers of length",
	kind: 'runtime',
	html: '<button>set</button><p>1 0</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '4 0,3');
	}
});
