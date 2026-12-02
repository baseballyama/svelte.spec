import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.const-mutation', 'legacy.state.mutation'],
	description: 'A const binding mutated inside a function of the instance script and referenced in the template is legacy state',
	kind: 'runtime',
	html: '<button>0</button>',
	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
