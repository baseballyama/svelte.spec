import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.owned-derived.reconnect'],
	description: 'When a disconnected derived whose dependency changed is read again, it is re-evaluated and the new evaluation creates new owned effects; the teardown of the old owned effect, already called on disconnection, is not called again. Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>toggle</button><button>n</button><p>0</p>',
	test({ assert, target, logs, flushSync }) {
		const [toggle, inc] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['evaluate 0', 'owned run 0']);
		logs.length = 0;
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['owned teardown 0']);
		logs.length = 0;
		inc.click();
		flushSync();
		assert.deepEqual(logs, []);
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>n</button><p>1</p>');
		assert.deepEqual(logs, ['evaluate 1', 'owned run 1']);
	}
});
