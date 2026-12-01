import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.class-expression'],
	description: 'The name of a class expression is a binding inside the class body, which shadows reactive state of the same name',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>function 0</button>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>function 1</button>');
	}
});
