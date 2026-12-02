import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.immutable.equality'],
	description: 'In an immutable component, a mutation of an array element does not update the template; replacing the array does (ported from runtime-legacy/immutable-each-equals)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync }) {
		const buttons = target.querySelectorAll('button');
		buttons[0].click();
		flushSync();
		assert.deepEqual([...target.querySelectorAll('p')].map((p) => p.textContent), ['false', 'false']);
		buttons[3].click();
		flushSync();
		assert.deepEqual([...target.querySelectorAll('p')].map((p) => p.textContent), ['true', 'true']);
	}
});
