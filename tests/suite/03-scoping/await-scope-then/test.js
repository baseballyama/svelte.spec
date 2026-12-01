import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.await","scope.shadowing"],
	description: "The then value is visible only in the then branch and shadows an outer binding there",
	kind: 'runtime',
	html: "<p>pending object outer</p><p>outer</p>",

	async test({ target, assert }) {
		await new Promise((r) => setTimeout(r, 0));
		assert.htmlEqual(target.innerHTML, '<p>value</p><p>outer</p>');
	}
});
