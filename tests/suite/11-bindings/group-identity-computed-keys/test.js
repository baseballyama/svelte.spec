import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.identity', 'bind.group.checkbox'],
	description: 'Binding expressions with different computed keys (lists[i] and lists[j]) are in different binding groups even when the keys are equal: a change assigns an array built from the members of its own group only',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [x, y, z] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		x.click();
		flushSync();
		assert.equal(output.textContent, '[["x"]]');
		z.click();
		flushSync();
		assert.equal(output.textContent, '[["x","z"]]');
		y.click();
		flushSync();
		assert.equal(output.textContent, '[["y"]]');
		assert.deepEqual([x.checked, y.checked, z.checked], [false, true, false]);
	}
});
