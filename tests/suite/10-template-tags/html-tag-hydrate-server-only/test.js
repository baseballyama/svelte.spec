import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.hydrate.mismatch", "html-tag.hydrate.warning"],
	description: "When hydrating, if the server value is non-empty and the client value is null, the server nodes are kept and hydration_html_changed is emitted",
	kind: "runtime",
	modes: ["hydrate"],
	compileOptions: {"dev":true},
	html: "<button>inc</button><p>a<i>server</i>z</p>",
	runtimeWarnings: ["hydration_html_changed"],

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>a<b>client</b>z</p>');
	}
});
