import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.reactive'],
	description: 'A prop whose value is computed from reactive state by the parent (an array spread from a SvelteSet) is updated when that state changes (ported from runtime-runes/props-spread-operator)',
	kind: 'runtime',
	html: '<button>+1</button><p>0, 1, 2</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>+1</button><p>0, 1, 2, 3</p>');
	}
});
