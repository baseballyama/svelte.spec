import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.legacy-order", "const.reactive"],
	description: "In legacy mode a const tag can reference a const tag that follows it",
	kind: "runtime",
	compileOptions: {"runes":false},
	html: "<button>inc</button><p>11 10</p>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>21 20</p>');
	}
});
