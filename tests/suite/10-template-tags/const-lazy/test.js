import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.lazy"],
	description: "The initializer of a const tag read several times is evaluated once per change of its dependencies (client)",
	kind: "runtime",
	modes: ["client", "hydrate"],
	html: "<button>inc</button><p>2 2 2</p>",

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['compute 1']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>4 4 4</p>');
		assert.deepEqual(logs, ['compute 1', 'compute 2']);
	}
});
