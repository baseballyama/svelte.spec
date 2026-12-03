import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.lazy.expression'],
	description: 'A derived expression that calls, with no arguments, a const binding declared after the derived declaration does not throw a ReferenceError when the declaration is evaluated: the callee is read when the derived is first read, after the binding is initialized',
	kind: 'runtime',
	html: '<button>count 0</button>',
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>count 1</button>');
	}
});
