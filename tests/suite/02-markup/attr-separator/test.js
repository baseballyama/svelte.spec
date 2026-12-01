import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.syntax.separator","attr.syntax.equals-whitespace"],
	description: "Attributes need no separating white space after a quote; white space may surround `=`",
	kind: "runtime",
	html: "<div a=\"1\" b=\"2\" c=\"3\" d=\"4\"></div>"
});
