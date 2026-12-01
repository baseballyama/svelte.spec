import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.this-binding"],
	description: "An arrow function stored in a field keeps the instance as this when passed as an event handler",
	kind: 'runtime',
	html: '<button>reset</button><button>clear</button><p>[draft]</p>',

	test({ target, assert, flushSync }) {
		const [reset, clear] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		reset.click();
		flushSync();
		assert.equal(p.textContent, '[]');

		clear.click();
		flushSync();
		assert.equal(p.textContent, '[cleared]');
	}
});
