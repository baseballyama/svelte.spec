import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.mutate.warning', 'bindable.fallback.proxy'],
	description: 'Mutating the proxied fallback of a bindable prop the parent did not pass does not warn and updates the DOM',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>0</button>',
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
