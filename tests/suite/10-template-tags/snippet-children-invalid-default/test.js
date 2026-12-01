import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.invalid-default"],
	description: "When a parent uses a let: directive on a component, rendering children with a render tag throws invalid_default_snippet",
	kind: "runtime",
	runtimeError: "invalid_default_snippet"
});
