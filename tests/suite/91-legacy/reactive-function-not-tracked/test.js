import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dependencies'],
	description: 'State read only inside a function called by a reactive statement is not a dependency',
	kind: 'runtime',
	html: '<button>inc</button><p>0 0</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>1 0</p>');
	}
});
