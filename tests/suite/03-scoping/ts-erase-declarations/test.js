import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.erase.declarations"],
	description: "Interfaces, type aliases, declare declarations, overloads and declare fields are removed",
	kind: 'runtime',
	html: "<p>false,true,1,string</p>"
});
