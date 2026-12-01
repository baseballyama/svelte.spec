import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.implicit-declaration'],
	description: 'A reactive assignment to a variable that is already declared assigns that variable; no new binding is declared',
	kind: 'runtime',
	html: '<button>2</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>4</button>');
	}
});
