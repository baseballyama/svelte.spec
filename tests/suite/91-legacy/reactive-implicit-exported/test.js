import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.implicit-declaration'],
	description: 'A binding that a reactive statement declares implicitly works as reactive state when an export specifier names it (whether it is a prop or an export is implementation-defined, and nothing is passed for it)',
	kind: 'runtime',
	html: '<button>2</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>4</button>');
	}
});
