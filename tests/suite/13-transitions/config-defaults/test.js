import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.config.defaults', 'transition.run.zero'],
	description: 'A configuration that is undefined, null or {} describes a transition that starts and finishes synchronously',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, logs }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		for (const name of ['undefined', 'null', 'empty']) {
			assert.deepEqual(logs.filter((l) => l.startsWith(name + ' ')), [`${name} introstart`, `${name} introend`]);
		}
		assert.equal(logs.length, 6);

		logs.length = 0;
		toggle.click();
		flushSync();
		for (const name of ['undefined', 'null', 'empty']) {
			assert.deepEqual(logs.filter((l) => l.startsWith(name + ' ')), [`${name} outrostart`, `${name} outroend`]);
		}
		assert.equal(logs.length, 6);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
