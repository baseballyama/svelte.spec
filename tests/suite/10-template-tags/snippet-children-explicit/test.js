import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.children-explicit"],
	description: "An explicit children snippet is passed as the children prop and receives the arguments of the child render tag",
	kind: "runtime",
	html: "<ul><li>0:a</li><li>1:b</li></ul>"
});
