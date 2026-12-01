import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.raw.mutation-not-reactive"],
	description: "Mutating the value of a $state.raw variable does not update the template; reassigning it does",
	kind: 'runtime',
	html: '<button>push</button><button>reassign</button><p>1</p>',

	test({ target, assert, flushSync }) {
		const [push, reassign] = target.querySelectorAll('button');
		const p = target.querySelector('p');

		push.click();
		flushSync();
		assert.equal(p.textContent, '1');

		reassign.click();
		flushSync();
		assert.equal(p.textContent, '1,2');
	}
});
