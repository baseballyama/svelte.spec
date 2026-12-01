import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dependencies'],
	description: 'Dependencies are the variables referenced in the statement; an assignment inside a called function is not seen by the ordering',
	kind: 'runtime',
	html: '<button>inc</button><p>0 0 0</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>1 1 1</p>');
	}
});
