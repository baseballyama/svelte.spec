import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.outside'],
	description: 'beforeUpdate called outside component initialization (in an event handler of a legacy mode component) throws lifecycle_outside_component (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>run</button><output></output>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'lifecycle_outside_component');
	}
});
