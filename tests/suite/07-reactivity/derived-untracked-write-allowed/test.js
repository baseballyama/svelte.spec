import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.unsafe-mutation.untracked'],
	description: 'A write made inside untrack() while a derived runs does not throw state_unsafe_mutation',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '4');
		assert.htmlEqual(output.innerHTML, '2');
	}
});
