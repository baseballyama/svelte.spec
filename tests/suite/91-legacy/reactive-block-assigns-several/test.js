import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.topological', 'legacy.reactive.statement-kinds'],
	description: 'A block statement that assigns several bindings runs before a statement that depends on them, even when it comes later in the source (ported from runtime-legacy/reactive-values-second-order)',
	kind: 'runtime',
	html: '<p>11</p><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>22</p><button>x</button>');
	}
});
