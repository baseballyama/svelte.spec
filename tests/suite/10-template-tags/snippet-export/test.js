import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.export.valid"],
	description: "A snippet exported from the module script (also under an alias) can be imported and rendered by another component",
	kind: "runtime",
	html: "<button>inc</button><p>1 + 2 = 3</p><p>3 + 4 = 7</p>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>2 + 2 = 4</p><p>3 + 4 = 7</p>');
	}
});
