import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-ignore"],
	description: "svelte-ignore comments suppress the ownership warnings",
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>0</button><p>a</p>',
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>a</p>');
	}
});
