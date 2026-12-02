import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.initial-value", "state.decl.write", "state.server.value"],
	description: "State variables hold edge-case initial values (null, NaN, 0, empty string, a large bigint, a non-ASCII string, a symbol) and can be reassigned to other edge values",
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'true [] true 0 [] 100000000000000000000 日本語 🎉 9007199254740991 symbol');
		target.querySelector('button').click();
		flushSync();
		assert.equal(output.textContent, 'false [] false 0 [x] 100000000000000000001  Infinity object');
	}
});
