import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.lazy.expression', 'derived.lazy'],
	description: 'The derived expression, including the callee of a call without arguments, is evaluated only when the derived is read: a function variable reassigned after the declaration but before the first read is the one called',
	kind: 'runtime',
	html: '<button>second 0</button>',
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>second 1</button>');
	}
});
