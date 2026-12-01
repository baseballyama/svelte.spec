import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.predeclared"],
	description: "A field declaration without initializer does not hide a state field declared in the constructor",
	kind: 'runtime',
	html: '<button>0</button><button>a</button>',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>ab</button>');
	}
});
