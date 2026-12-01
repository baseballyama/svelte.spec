import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.ownership-mutation"],
	description: "A component mounted with mount() outside of any component has no parent: mutating its state-proxy prop does not warn (development mode, client only: mount is called in an event handler)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		target.querySelector('div button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('div').innerHTML, '<button>1</button>');
	}
});
