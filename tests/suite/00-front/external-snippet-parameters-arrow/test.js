import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.snippet-parameters.arrow"],
	description: "Snippet parameters may have defaults and destructuring",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: "<p>123</p><p>456</p>"
});
