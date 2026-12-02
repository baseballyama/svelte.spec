import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.syntax.ts-erasure', 'bind.component.set'],
	description: 'TypeScript wrappers around the binding expression of a component prop binding are erased: the prop reads and assigns the unwrapped target',
	kind: 'runtime',
	html: '<button>x</button><button>x</button><output>x</output>',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		flushSync();
		b.click();
		flushSync();
		assert.equal(target.querySelector('output').textContent, 'x!!');
	}
});
