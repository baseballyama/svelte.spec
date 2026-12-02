import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.transparent'],
	description: 'A traced effect that writes the state it reads behaves as without $inspect.trace: it re-runs until the state settles and reaches the same final state (ported from runtime-runes/inspect-trace-reassignment; no server mode: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	html: '<input type="checkbox"><button>0</button>',

	test({ target, assert, flushSync, logs }) {
		const [count] = target.querySelectorAll('button');
		count.click();
		flushSync();
		target.querySelector('input').click();
		flushSync();
		assert.equal(count.textContent, '3');
	}
});
