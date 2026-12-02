import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.mutate.proxy', 'props.read.reactive'],
	description: 'When the parent mutates a state proxy it passed as a prop, each blocks in the child (unkeyed and keyed) that read it are updated (ported from runtime-runes/props-array-each)',
	kind: 'runtime',
	html: '<button>add</button><p>1</p><p>1</p><p>1</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add</button><p>1</p><p>2</p><p>1</p><p>2</p><p>1</p><p>2</p>');
	}
});
