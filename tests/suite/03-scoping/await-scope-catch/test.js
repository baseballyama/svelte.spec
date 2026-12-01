import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.await","scope.shadowing"],
	description: "The catch error is visible only in the catch branch (reference defect: on the client, references to the shadowed outer binding outside the catch branch read the wrong value)",
	kind: 'runtime',
	html: "<p>pending outer</p><p>outer</p>",

	async test({ target, assert }) {
		await new Promise((r) => setTimeout(r, 0));
		assert.htmlEqual(target.innerHTML, '<p>boom</p><p>outer</p>');
	}
});
