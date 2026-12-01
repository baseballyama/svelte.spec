import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.hydrate.mismatch", "html-tag.hydrate.warning"],
	description: "When hydrating, if the server value is null and the client value is non-empty, the (empty) server content is kept, hydration_html_changed is emitted, and a later change inserts the new value",
	kind: "runtime",
	modes: ["hydrate"],
	compileOptions: {"dev":true},
	html: "<button>inc</button><p>az</p>",
	runtimeWarnings: ["hydration_html_changed"],

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>a<b>client 1</b>z</p>');
	}
});
