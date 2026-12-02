import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override","derived.server.override","derived.override.binding"],
	description: "A derived assigned by a function called during the initialization of the component holds the assigned value, on the client and on the server; a derived read through a getter and bound with bind:value renders its value (ported from runtime-runes/derived-leading-comments)",
	kind: "runtime",
	ssrHtml: "<p>y:y</p> <p>LATER</p> <input value=\"LATER\">",
	html: "<p>y:y</p> <p>LATER</p> <input>",
	test({ assert, target }) {
		assert.equal(target.querySelector('input').value, 'LATER');
	}
});
