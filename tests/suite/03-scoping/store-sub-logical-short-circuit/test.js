import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.compound'],
	description: 'A logical assignment to a store subscription that short-circuits (??= on a non-nullish value, &&= on a falsy value, ||= on a truthy value) evaluates to the current value and leaves the value unchanged; one that does not short-circuit (&&= on a truthy value, ||= on a falsy value) evaluates to and stores the new value. Whether set is called on a short-circuit is implementation-defined and not observed',
	kind: 'runtime',
	html: '<button>go</button><p>x 0 o t </p>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['x', 0, 'o', 'u', 'v']]);
		assert.htmlEqual(target.innerHTML, '<button>go</button><p>x 0 o u v</p>');
	}
});
