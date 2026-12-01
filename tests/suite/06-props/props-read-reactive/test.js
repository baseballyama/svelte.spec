import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.reactive'],
	description: 'A prop read in the child template updates when the value passed by the parent changes',
	kind: 'runtime',
	html: '<button>inc</button><p>0</p>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>1</p>');
	}
});
