import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.select.default-value"],
	description: "defaultValue of a select marks the matching options as selected on the client and on the server",
	kind: "runtime",
	compileOptions: { runes: true },
	html: '<button>go</button> <select><option>a</option><option selected="">b</option><option>c</option></select> <select multiple=""><option selected="">a</option><option>b</option><option selected="">c</option></select>',
	test: ({ target, assert, flushSync }) => {
		const [single, multiple] = target.querySelectorAll('select');
		assert.equal(single.value, 'b');
		assert.equal(single.hasAttribute('defaultValue'), false);
		assert.deepEqual([...multiple.selectedOptions].map((o) => o.value), ['a', 'c']);
		target.querySelector('button').click();
		flushSync();
		assert.equal(single.options[2].hasAttribute('selected'), true);
		assert.equal(single.options[1].hasAttribute('selected'), false);
	}
});
