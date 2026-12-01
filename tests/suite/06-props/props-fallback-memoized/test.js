import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.fallback.memo'],
	description: 'While the state read by the fallback is unchanged, the fallback is evaluated once and the same value is reused when the prop becomes undefined again (no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>toggle</button><p>fallback 1</p>',

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>given 2</p>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>fallback 2</p>');
		assert.deepEqual(logs, ['make']);
	}
});
