import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.assignment-value-stale"],
	description: "Using the value of an assignment to a proxy property warns in development mode when it differs from the stored proxy",
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>null</button>',
	runtimeWarnings: ['assignment_value_stale'],

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>[]</button>');

		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>[1]</button>');
	}
});
