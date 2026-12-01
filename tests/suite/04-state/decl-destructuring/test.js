import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.destructuring"],
	description: "Each identifier of a destructuring $state declaration is its own state variable; object values are deeply reactive",
	kind: 'runtime',
	html: '<button>1</button><button>10</button>',

	test({ target, assert, flushSync }) {
		const [first, second] = target.querySelectorAll('button');
		first.click();
		flushSync();
		second.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button><button>11</button>');
	}
});
