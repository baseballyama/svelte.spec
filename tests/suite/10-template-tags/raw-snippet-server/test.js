import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.raw.server"],
	description: "createRawSnippet on the server outputs the trimmed result of render, with getters for the arguments; setup is not called",
	kind: "ssr",
	html: "<button>inc</button><button>hide</button><p>count: 1</p>",

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['render']);
	}
});
