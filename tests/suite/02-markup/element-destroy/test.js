import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.element.destroy"],
	description: "Elements are removed when their fragment is destroyed",
	kind: "runtime",
	compileOptions: {"runes":true},
	html: "<button>go</button> <div><span>x</span></div>",
	test: ({ target, assert, flushSync }) => {
		const div = target.querySelector('div');
		target.querySelector('button').click();
		flushSync();
		assert.equal(div.isConnected, false);
		assert.htmlEqual(target.innerHTML, '<button>go</button>');
	}
});
