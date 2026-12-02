import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.once-per-flush', 'legacy.reactive.topological'],
	description: 'Writes made by reactive statements (also through a called function) do not re-run the statements in the same flush, so mutually dependent statements do not loop (ported from runtime-legacy/reactive-assignment-prevent-loop)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>1 / 1</button>',
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [2, 1]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [2, 1, 2, 1]);
		assert.htmlEqual(target.innerHTML, '<button>3 / 2</button>');
	}
});
