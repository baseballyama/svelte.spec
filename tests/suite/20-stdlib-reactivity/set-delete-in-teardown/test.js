import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.set.iterate'],
	description: 'Deleting an element, from an onDestroy teardown, of a SvelteSet that a $derived class field created re-runs the each block that iterates the set, in the same flush (ported from runtime-runes/props-derived-teardown)',
	kind: 'runtime',
	html: '<button>toggle</button><p>teardown</p><output><span>1</span><span>2</span><span>3</span></output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><output><span>1</span><span>3</span></output>');
		// showing the component again does not bring the element back
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>1</span><span>3</span>');
	}
});
