import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.fallback.not-proxied'],
	description: 'An object fallback of a non-bindable prop is not made deeply reactive: mutating it does not update the DOM',
	kind: 'runtime',
	html: '<button>0</button>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>0</button>');
	}
});
