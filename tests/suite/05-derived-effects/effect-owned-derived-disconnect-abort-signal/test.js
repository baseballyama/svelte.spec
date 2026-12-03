import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.owned-derived.disconnect","effect.owned-derived.reconnect"],
	description: "An effect created by a class constructed in a derived has its teardown called (and its abort signal aborted) when the derived is disconnected, so the state it writes from a callback stays unchanged while disconnected; on reconnection it runs again without the derived being re-evaluated, and its writes are reflected (ported from runtime-runes/effect-inside-derived-frozen)",
	kind: 'runtime',
	modes: ["client","server","hydrate"],
	html: "<button>toggle</button><button>run</button><p>hello: 0</p>",
	test({ assert, target, logs, flushSync, raf }) {
		const [toggle, run] = target.querySelectorAll('button');
		run.click();
		flushSync();
		assert.deepEqual(logs, []);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>run</button><p>hello: 1</p>');
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['aborted']);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>run</button>');
		run.click();
		flushSync();
		run.click();
		flushSync();
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>run</button><p>hello: 1</p>');
		run.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>run</button><p>hello: 2</p>');
		assert.deepEqual(logs, ['aborted']);
	}
});
