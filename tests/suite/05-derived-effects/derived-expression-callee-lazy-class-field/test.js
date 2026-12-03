import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.lazy.expression', 'derived.class-field'],
	description: 'The derived expression of a derived class field, including the callee of a call without arguments, is evaluated when the field is first read: a function variable reassigned after the instance was created but before the first read is the one called',
	kind: 'runtime',
	html: '<button>second 0</button>',
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>second 1</button>');
	}
});
