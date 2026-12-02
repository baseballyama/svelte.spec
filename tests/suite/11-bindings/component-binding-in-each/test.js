import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.get', 'bind.component.set'],
	description: 'Prop bindings inside a keyed each block read and assign the place denoted by the binding expression at the time of each access, also after the items are reordered (from the Svelte test component-binding-each)',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [output] = target.querySelectorAll('output');
		const children = () => [...target.querySelectorAll('button:not(.rev)')];
		children()[1].click();
		flushSync();
		assert.equal(output.textContent, 'a,b!');
		target.querySelector('.rev').click();
		flushSync();
		assert.deepEqual(children().map((c) => c.textContent), ['b!', 'a']);
		children()[1].click();
		flushSync();
		assert.equal(output.textContent, 'b!,a!');
	}
});
