import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.bind.this.dynamic', 'bind.this.destroy'],
	description: 'After the outros of a replaced component instance have finished, bind:this still holds the new instance (expected failure: the teardown of the reference reads the value the binding had before the switch and assigns null; client only: transitions do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, raf }) {
		const output = target.querySelector('output');
		assert.equal(output.textContent, 'a');

		target.querySelector('button').click();
		flushSync();
		assert.equal(output.textContent, 'b');

		raf.tick(200);
		flushSync();
		assert.equal(target.querySelectorAll('p').length, 1);
		assert.equal(output.textContent, 'b');
	}
});
