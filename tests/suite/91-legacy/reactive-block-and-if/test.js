import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.statement-kinds'],
	description: 'The body of a reactive statement may be any statement, such as a block or an if statement',
	kind: 'runtime',
	html: '<button>1</button><p>odd 1</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button><p>even 1,2</p>');
	}
});
