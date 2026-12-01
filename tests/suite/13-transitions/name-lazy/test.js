import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.name.lazy'],
	description: 'The function reference of a transition directive is evaluated when a transition is requested, so a reassigned function is used by later transitions of the same element',
	kind: 'runtime',
	html: '<button>toggle</button><button>switch</button>',

	test({ target, assert, flushSync, logs }) {
		const [toggle, change] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		const p = target.querySelector('p');
		change.click();
		flushSync();
		assert.equal(target.querySelector('p'), p);
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['a', 'b']);
	}
});
