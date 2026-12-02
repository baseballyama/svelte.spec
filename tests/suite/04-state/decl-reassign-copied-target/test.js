import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.write", "state.proxy.proxyable", "state.proxy.target-unchanged"],
	description: "Reassigning state variables with a copy of every own key of the original target, or a frozen copy, stores fresh proxies with the new values (port of runtime-runes/state-reuse, development mode)",
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>state1.value: a state2.value: a</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>state1.value: b state2.value: b</button>');
	}
});
