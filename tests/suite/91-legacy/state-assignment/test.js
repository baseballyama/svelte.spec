import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.assignment'],
	description: 'Assigning a top-level let declared in the instance script updates the template',
	kind: 'runtime',
	html: '<button>clicks: 0</button>',
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 1</button>');
		button.click();
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 3</button>');
	}
});
