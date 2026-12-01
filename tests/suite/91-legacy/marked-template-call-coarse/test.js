import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.template.coarse'],
	description: 'In a marked legacy component, an expression with a call depends only on the variables it references directly',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>0</button><p>0</p>',
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>0</p>');
	}
});
