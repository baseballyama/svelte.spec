import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.instance.destroy', 'component.instance.independent'],
	description: 'A component element that is removed and inserted again creates a new instance with fresh state; the old instance was destroyed',
	kind: 'runtime',
	html: '<p><button>toggle</button></p><button>0</button>',

	test({ target, assert, flushSync, logs }) {
		const toggle = target.querySelector('p button');
		const child = () => target.querySelector('main > button');
		child().click();
		flushSync();
		assert.equal(child().textContent, '1');

		toggle.click();
		flushSync();
		assert.equal(child(), null);
		toggle.click();
		flushSync();
		assert.equal(child().textContent, '0');
		assert.deepEqual(logs, ['mount', 'destroy', 'mount']);
	}
});
