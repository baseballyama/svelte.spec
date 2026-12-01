import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.boundary-const-reference"],
	description: "Without experimental.async, a failed snippet of svelte:boundary can read const tags and declaration tags of the boundary content",
	kind: "runtime",
	html: "<button>inc</button><p>ok 10 42</p>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>failed 20 42</p>');
	}
});
