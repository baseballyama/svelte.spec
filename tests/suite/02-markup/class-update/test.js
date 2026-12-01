import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.class.update"],
	description: "The class is recomputed when the value changes",
	kind: "runtime",
	compileOptions: {"runes":true},
	html: "<button>go</button> <div class=\"base\"></div>",
	test: ({ target, assert, flushSync }) => {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('div').className, 'base on');
	}
});
