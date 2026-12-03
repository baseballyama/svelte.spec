import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.tla.for-await', 'source.tla.instance-experimental', 'mode.for-await'],
	description: 'Near miss: for await inside a function of the instance script is accepted without experimental.async',
	kind: 'runtime',
	html: '<button>0</button>',
	async test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		await new Promise((r) => setTimeout(r, 0));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>3</button>');
	}
});
