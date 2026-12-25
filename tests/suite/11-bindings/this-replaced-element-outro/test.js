import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.destroy'],
	description: 'When an element whose outro has finished is destroyed, a binding that another element has taken over in the meantime is not assigned null (expected failure: the teardown of the reference reads the value the binding had before the switch; client only: transitions do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, raf }) {
		const output = target.querySelector('output');
		assert.equal(output.textContent, 'first');

		target.querySelector('button').click();
		flushSync();
		assert.equal(output.textContent, 'second');

		raf.tick(200);
		flushSync();
		assert.equal(target.querySelectorAll('p').length, 1);
		assert.equal(output.textContent, 'second');
	}
});
