import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.valid", "state.proxy.proxyable", "state.raw.contains-proxy"],
	description: "A $state declared inside an event handler creates a state proxy that stays reactive after the handler returns (adapted from runtime-runes/state-in-template)",
	kind: 'runtime',
	html: '<button>add</button><button>rename</button>',

	test({ target, assert, flushSync }) {
		const [add, rename] = target.querySelectorAll('button');
		add.click();
		flushSync();
		add.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add</button><button>rename</button><p>a0</p><p>a1</p>');
		rename.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add</button><button>rename</button><p>renamed</p><p>a1</p>');
	}
});
