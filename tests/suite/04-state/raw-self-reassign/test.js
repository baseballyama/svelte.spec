import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.raw.mutation-not-reactive", "state.equality.strict"],
	description: "Reassigning a $state.raw variable to the same (mutated) object is not a change; assigning a new object is",
	kind: 'runtime',
	html: '<button>self</button><button>copy</button><p>1</p>',

	test({ target, assert, flushSync }) {
		const [self, copy] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		self.click();
		flushSync();
		assert.equal(p.textContent, '1');
		copy.click();
		flushSync();
		assert.equal(p.textContent, '1,2');
	}
});
