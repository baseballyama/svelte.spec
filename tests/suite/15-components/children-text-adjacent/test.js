import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children'],
	description: 'Text content passed as children is rendered next to text of the child without being merged with it, and stays live (ported from runtime-runes/component-dont-fuse-whitespace)',
	kind: 'runtime',
	html: '<button>change</button><p>text before the render tag content of the parent</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button><p>text before the render tag changed</p>');
	}
});
