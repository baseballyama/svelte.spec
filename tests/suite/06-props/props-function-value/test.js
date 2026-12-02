import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.value', 'props.read.reactive', 'props.fallback.undefined'],
	description: 'A function passed as a prop is used as it is, not as a fallback getter, and is replaced when the parent passes a new function; a function fallback is used when no value is passed (ported from runtime-runes/props-default-value-function)',
	kind: 'runtime',
	html: '<button>inc</button><p>0</p><p>0</p><p>-1</p><p>-1</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>1</p><p>1</p><p>-1</p><p>-1</p>');
	}
});
