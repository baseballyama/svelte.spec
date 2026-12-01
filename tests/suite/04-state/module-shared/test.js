import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.module.shared", "state.module.import-reactive"],
	description: "State exported by a Svelte module is shared by every component that reads it (no hydrate mode: module state is shared between the modes of a test, so it would start from the value left by the client mode)",
	kind: 'runtime',
	modes: ['client', 'server'],
	html: '<button>0</button><button>0</button>',

	test({ target, assert, flushSync }) {
		const [first] = target.querySelectorAll('button');
		first.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>1</button>');
	}
});
