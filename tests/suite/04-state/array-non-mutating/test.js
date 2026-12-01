import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.array.non-mutating"],
	description: "Non-mutating array methods in a reaction track the elements and length they read",
	kind: 'runtime',
	html: '<button>finish</button><button>add</button><p>1 true ox</p>',

	test({ target, assert, flushSync }) {
		const [finish, add] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		finish.click();
		flushSync();
		assert.equal(p.textContent, '0 true xx');

		add.click();
		flushSync();
		assert.equal(p.textContent, '1 true xxo');
	}
});
