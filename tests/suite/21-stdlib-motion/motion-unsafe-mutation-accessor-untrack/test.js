import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.motion.unsafe-mutation.accessors'],
	description: 'Assigning the accessor properties of a Spring or Tween created outside a derived, inside untrack while the derived is evaluated, does not throw and takes effect',
	kind: 'runtime',
	html: '<button>go</button><p>none</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '0.5 0.25 0.125 3 4');
	}
});
