import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.in-reaction'],
	description: 'getContext called by a derived of a component works when the derived is first computed and when it is recomputed after initialization (ported from runtime-runes/derived-get-context)',
	kind: 'runtime',
	html: '<button>0</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>10</button>');
	}
});
