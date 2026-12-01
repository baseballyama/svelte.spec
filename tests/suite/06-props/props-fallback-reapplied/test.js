import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.fallback.reapply'],
	description: 'The fallback applies again whenever the passed value becomes undefined',
	kind: 'runtime',
	html: '<button>toggle</button><p>given</p>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>fallback</p>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>again</p>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>fallback</p>');
	}
});
