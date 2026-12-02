import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.pending"],
	description: "$effect.pending() inside a svelte:boundary with no asynchronous work is 0, initially and after an update, on the client, the server and after hydration",
	kind: "runtime",
	html: "<p>0 0</p><button>inc</button>",
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>0 1</p><button>inc</button>');
	}
});
