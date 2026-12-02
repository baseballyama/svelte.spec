import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.fallback.lazy', 'props.fallback.init', 'props.fallback.memo'],
	description: 'Non-simple fallbacks of props that have a value are not evaluated at initialization and are evaluated once when the value becomes undefined; fallbacks already in use are not evaluated again (ported from runtime-runes/props-default-value-lazy)',
	kind: 'runtime',
	html: '<p>0 0 1 1</p><button>undefined</button>',

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['nested.fallback_value', 'fallback_fn']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1 1 1 1</p><button>undefined</button>');
		assert.deepEqual(logs, ['nested.fallback_value', 'fallback_fn', 'nested.fallback_value', 'fallback_fn']);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['nested.fallback_value', 'fallback_fn']);
	}
});
