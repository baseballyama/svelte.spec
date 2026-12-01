import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.raw.hydrate"],
	description: "When hydrating, a raw snippet adopts the server element: render is not called, setup receives the adopted element",
	kind: "runtime",
	modes: ["hydrate"],
	html: "<button>inc</button><button>hide</button><p>count: 1</p>",

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['setup p']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>hide</button><p>count: 2</p>');
	}
});
