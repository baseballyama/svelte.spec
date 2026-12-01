import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.const-mutation'],
	description: 'A top-level const whose value is mutated is reactive',
	kind: 'runtime',
	html: '<button>0</button>',
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
