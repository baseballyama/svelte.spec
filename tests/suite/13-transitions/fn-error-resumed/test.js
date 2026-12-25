import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.error'],
	description:
		'An exception thrown when the configuration of an intro is obtained because its content is selected again during its outro is passed to the nearest boundary enclosing the construct that shows the content, not to a boundary inside the content',
	kind: 'runtime',
	html: '<button>toggle</button><p></p>',

	test({ target, assert, flushSync, raf, logs }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		raf.tick(50);
		assert.deepEqual(logs, []);
		button.click();
		flushSync();
		assert.deepEqual(logs, ['outer in']);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><i>outer failed</i>');
	}
});
