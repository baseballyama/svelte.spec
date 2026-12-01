import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.lang","ts.erase.expressions","ts.erase.annotations"],
	description: "TypeScript in template expressions, each contexts, const tags and snippets is erased",
	kind: 'runtime',
	html: "<p>A</p><span>0</span><button>inc</button>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>A</p><span>2</span><button>inc</button>');
	}
});
