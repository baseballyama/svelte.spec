import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.stop-managed', 'event.delegate.nested-roots'],
	description: 'In an application mounted inside another one, a managed listener that stops propagation does not prevent the next managed listener of the same element, and the delegated handler of a descendant runs once per click (ported from runtime-runes/event-on-nested-root). Client only: the nested application is mounted in onMount.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	test({ assert, target, flushSync }) {
		const [open] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '0:false');
		for (let i = 1; i <= 2; i++) {
			open.click();
			flushSync();
			assert.htmlEqual(output.innerHTML, `${i - 1}:true`);
			const [, action] = target.querySelectorAll('button');
			action.click();
			flushSync();
			assert.htmlEqual(output.innerHTML, `${i}:false`);
			assert.equal(target.querySelector('[role="dialog"]'), null);
		}
	}
});
