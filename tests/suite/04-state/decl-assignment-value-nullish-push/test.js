import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.assignment-value", "state.decl.logical-assignment"],
	description: "(items ??= []).push(...) on a state variable pushes into the stored state proxy, because the value of the assignment is the proxy (port of runtime-runes/proxy-coercive-assignment)",
	kind: 'runtime',
	html: '<button>items: null</button>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>items: [0]</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>items: [0,1]</button>');
	}
});
