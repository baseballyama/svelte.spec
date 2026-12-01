import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.hydrate.adopt", "html-tag.hydrate.mismatch", "html-tag.hydrate.warning"],
	description: "When hydrating, the server HTML is kept even if the client value differs, a dev warning is emitted, and a later change replaces it ($effect.tracking() is true only in client template effects)",
	kind: "runtime",
	modes: ["hydrate"],
	compileOptions: {"dev":true},
	html: "<button>inc</button><div><i>server</i></div>",
	runtimeWarnings: ["hydration_html_changed"],

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><div><b>client 1</b></div>');
	}
});
