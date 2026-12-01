import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.spread.removed","attr.spread.update"],
	description: "A spread is re-applied on change; properties that disappear are removed",
	kind: "runtime",
	compileOptions: {"runes":true},
	html: "<button>go</button> <div a=\"1\" b=\"2\"></div>",
	test: ({ target, assert, flushSync }) => {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button> <div a="3"></div>');
	}
});
