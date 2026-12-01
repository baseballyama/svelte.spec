import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.constructor-position", "state.field.subclass"],
	description: "State fields work across a base class and a subclass whose constructor declares a state field after super() and another statement",
	kind: 'runtime',
	html: '<button>CLICKS: 0</button><button>rename</button>',

	test({ target, assert, flushSync }) {
		const [inc, rename] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		rename.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>taps: 1</button><button>rename</button>');
	}
});
