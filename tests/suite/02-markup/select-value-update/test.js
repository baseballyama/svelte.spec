import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.select.value-update"],
	description: "The selection follows changes of the value attribute and of the options",
	kind: "runtime",
	compileOptions: {"runes":true},
	test: async ({ target, assert, flushSync, tick }) => {
		const [v, o] = target.querySelectorAll('button');
		const select = target.querySelector('select');
		assert.equal(select.value, 'a');
		v.click();
		flushSync();
		o.click();
		flushSync();
		await new Promise((r) => setTimeout(r, 0));
		assert.equal(select.value, 'c');
	}
});
