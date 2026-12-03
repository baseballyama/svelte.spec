import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.implicit-declaration'],
	description: 'An implicitly declared binding read only by a function of the instance script has the current value computed by its statement (ported from runtime-legacy/reactive-value-function-hoist)',
	kind: 'runtime',
	html: '<button>click</button><button class="inc">inc</button>',
	test({ target, assert, flushSync }) {
		const [b, inc] = target.querySelectorAll('button');
		b.click();
		assert.equal(b.textContent, '4');
		inc.click();
		flushSync();
		b.click();
		assert.equal(b.textContent, '9');
	}
});
