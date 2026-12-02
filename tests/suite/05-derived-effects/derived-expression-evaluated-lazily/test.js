import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.lazy.expression', 'derived.lazy'],
	description: 'The derived expression is evaluated when the derived is read, in the environment of the declaration: bindings reassigned or initialized after the declaration but before the first read have their current values (method calls, calls with arguments, a const declared later)',
	kind: 'runtime',
	html: '<button>second 0 | second 0 | late 0</button>',
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>second 1 | second 1 | late 1</button>');
	}
});
