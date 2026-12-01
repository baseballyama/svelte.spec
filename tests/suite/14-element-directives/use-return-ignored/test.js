import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.return.ignored"],
	description: "A falsy or primitive return value, or an object without update and destroy, is ignored",
	kind: 'runtime',
	html: '<button>inc</button><button>hide</button><div></div>',
	test({ target, assert, flushSync }) {
		const [inc, hide] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		hide.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>hide</button>');
	}
});
