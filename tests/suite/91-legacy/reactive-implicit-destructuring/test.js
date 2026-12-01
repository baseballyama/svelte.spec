import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.implicit-declaration'],
	description: 'A reactive destructuring assignment implicitly declares every undeclared identifier of its pattern',
	kind: 'runtime',
	html: '<button>set</button><p>1 2</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>set</button><p>10 20</p>');
	}
});
