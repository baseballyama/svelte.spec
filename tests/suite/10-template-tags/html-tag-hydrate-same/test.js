import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.hydrate.adopt", "html-tag.hydrate.warning"],
	description: "Hydrating an HTML tag whose value is unchanged adopts the server nodes without warnings",
	kind: "runtime",
	modes: ["hydrate"],
	compileOptions: {"dev":true},
	html: "<button>change</button><p><b>x</b>y</p>",
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button><p><i>z</i></p>');
	}
});
