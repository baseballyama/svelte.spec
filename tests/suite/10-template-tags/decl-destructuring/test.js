import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.destructuring"],
	description: "Destructuring and several declarators bind their names; later declarators can reference earlier ones, also with runes",
	kind: "runtime",
	html: "<button>1 2 3,4 3 6</button>",

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1 2 3,4 3 9</button>');
	}
});
