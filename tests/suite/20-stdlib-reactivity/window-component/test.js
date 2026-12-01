import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.window.server","lib.window.resize"],
	description: "A component renders undefined on the server and the live value on the client (no hydrate mode: the outputs differ by design)",
	kind: "runtime",
	modes: ["client","server"],
	html: "<p>1024</p>",
	ssrHtml: "<p>unknown</p>",

	test({ target, assert, flushSync, window }) {
		window.innerWidth = 500;
		window.dispatchEvent(new window.Event('resize'));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>500</p>');
		window.innerWidth = 1024;
	}
});
