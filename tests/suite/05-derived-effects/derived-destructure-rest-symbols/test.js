import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.destructure"],
	description: "An object rest element of a destructuring derived declarator collects own enumerable symbol-keyed properties and skips non-enumerable ones, as ECMAScript does (ported from runtime-runes/derived-rest-includes-symbol)",
	kind: "runtime",
	html: "<p>true false</p>"
});
