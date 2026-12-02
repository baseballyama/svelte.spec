import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-mutation"],
	description: "Mutating an unbound prop warns, and warns again for the new object after the parent replaces it (port of runtime-runes/non-local-mutation-discouraged; development mode)",
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>clicks: 0</button><button>reset</button>',
	runtimeWarnings: ['ownership_invalid_mutation', 'ownership_invalid_mutation'],

	test({ target, assert, flushSync }) {
		const [btn1, btn2] = target.querySelectorAll('button');
		btn1.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 1</button><button>reset</button>');
		btn2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 0</button><button>reset</button>');
		btn1.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 1</button><button>reset</button>');
	}
});
