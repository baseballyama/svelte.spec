import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.evaluate-once", "decl.before-use"],
	description: "A plain declaration is evaluated once per fragment instance and is not reactive; it is visible before the tag",
	kind: "runtime",
	html: "<button>inc</button><p>10 1</p>",

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['eval 10']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>10 2</p>');
		assert.deepEqual(logs, ['eval 10']);
	}
});
