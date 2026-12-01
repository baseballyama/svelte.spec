import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.select.multiple-invalid"],
	description: "A non-array value of a multiple select keeps the selection and warns in dev mode",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":true},
	runtimeWarnings: ["select_multiple_invalid_value"],
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('select').selectedOptions.length, 1);
	}
});
