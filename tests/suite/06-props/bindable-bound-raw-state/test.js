import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bound.write', 'bindable.mutation.notify', 'props.mutate.plain'],
	description: 'Bound to $state.raw in a runes parent, reassigning the prop writes back, but mutating it does not call the setter and updates nothing (ported from runtime-runes/state-raw-bindable)',
	kind: 'runtime',
	html: '<button>reassign</button><button>mutate</button><p>0</p>',

	test({ target, assert, flushSync }) {
		const [reassign, mutate] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		mutate.click();
		flushSync();
		assert.equal(p.textContent, '0');
		reassign.click();
		flushSync();
		assert.equal(p.textContent, '2');
		mutate.click();
		flushSync();
		assert.equal(p.textContent, '2');
	}
});
