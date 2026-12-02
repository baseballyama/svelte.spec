import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.read", "state.decl.write"],
	description: "Each raw state variable has its own source: an effect that reads x re-runs for x and not for y (port of runtime-runes/readonly-state)",
	kind: 'runtime',
	html: '<button>0</button><button>0</button>',

	test({ target, assert, flushSync, logs }) {
		const [b1, b2] = target.querySelectorAll('button');
		b1.click();
		b2.click();
		flushSync();
		assert.deepEqual(logs, [0, 1]);
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>1</button>');
	}
});
