import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.store'],
	description: 'A store subscription referenced by a reactive statement is a dependency',
	kind: 'runtime',
	html: '<button>x</button><p>2</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>x</button><p>4</p>');
	}
});
