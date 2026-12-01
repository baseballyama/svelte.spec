import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.module.shared"],
	description: "State in the module script of a component is shared by all its instances (no hydrate mode: module state is shared between the modes of a test, so it would start from the value left by the client mode)",
	kind: 'runtime',
	modes: ['client', 'server'],
	html: '<button>0</button><button>0</button>',

	test({ target, assert, flushSync }) {
		const [, second] = target.querySelectorAll('button');
		second.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>1</button>');
	}
});
