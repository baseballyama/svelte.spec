import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.bind.this.dynamic-resume', 'component.bind.this.dynamic', 'bind.this.destroy'],
	description: 'Switching a dynamic component back to a component whose branch is still outroing resumes that instance without binding it again: the binding keeps the other instance, and becomes null when its outros finish',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, raf }) {
		const [toB, toA] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		raf.tick(raf.time + 500);
		assert.equal(output.textContent, 'A');
		toB.click();
		flushSync();
		assert.equal(output.textContent, 'B');
		toA.click();
		flushSync();
		assert.equal(output.textContent, 'B');
		raf.tick(raf.time + 500);
		flushSync();
		assert.deepEqual([...target.querySelectorAll('p')].map((p) => p.textContent), ['A']);
		assert.equal(output.textContent, 'null');
	}
});
