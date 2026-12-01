import { defineTest } from '#harness';

export default defineTest({
	spec: ["conformance.runtime.error-code","conformance.diag.runtime-error"],
	description: "A runtime error thrown by the server runtime carries its code in production mode (an invalid dynamic element name during server rendering)",
	kind: "ssr",
	compileOptions: {"runes":true},
	runtimeError: "dynamic_element_invalid_tag"
});
