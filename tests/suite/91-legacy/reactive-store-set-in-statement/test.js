import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.writes', 'legacy.reactive.props'],
	description: 'A reactive statement of a child may set stores, including one that the parent reads to compute the prop the statement depends on (ported from runtime-legacy/store-updated-in-reactive-statement)',
	kind: 'runtime',
	html: '<p>0</p><span>0</span><button>1</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1</p><span>1</span><button>1</button>');
	}
});
