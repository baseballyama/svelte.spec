import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.dispatch', 'legacy.on.component'],
	description: 'A runes-mode child may create a dispatcher; its events reach the on: listeners of a legacy parent',
	kind: 'runtime',
	html: '<button>x</button><p>0</p>',
	test({ target, assert, flushSync }) {
		const b = target.querySelector('button');
		b.click();
		b.click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '2');
	}
});
