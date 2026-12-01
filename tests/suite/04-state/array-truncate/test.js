import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.array.truncate"],
	description: "Assigning a smaller length removes the elements beyond it",
	kind: 'runtime',
	html: '<button>truncate</button><button>extend</button><p>3 c true</p>',

	test({ target, assert, flushSync }) {
		const [truncate, extend] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		truncate.click();
		flushSync();
		assert.equal(p.textContent, '1 undefined false');

		extend.click();
		flushSync();
		assert.equal(p.textContent, '3 undefined false');
	}
});
