import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.reassign.for-head'],
	description: 'A prop that is the target of the head of a for-in statement is assigned by it, reactively',
	kind: 'runtime',
	html: '<button>none</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>y</button>');
	}
});
