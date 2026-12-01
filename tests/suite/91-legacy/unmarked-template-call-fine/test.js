import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.template.unmarked'],
	description: 'In an unmarked legacy component, an expression with a call depends on every state it reads while evaluated',
	kind: 'runtime',
	html: '<button>0</button><p>0</p>',
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>2</p>');
	}
});
