import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.set'],
	description: 'Binding a component prop to a store subscription sets the store when the child assigns the prop',
	kind: 'runtime',
	html: '<button>child 1</button><p>1 runes</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>child 2</button><p>2 runes</p>');
	}
});
