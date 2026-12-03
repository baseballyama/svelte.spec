import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.siblings', 'html-tag.update'],
	description: 'An HTML tag at the root of a child component keeps its position before the nodes that follow the component when its value changes (ported from runtime-legacy/raw-mustache-as-root and raw-mustache-inside-slot)',
	kind: 'runtime',
	html: '<button>Switch</button><p>Another first line</p><p>second</p><p>This line should be last.</p>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>Switch</button><p>First line</p><p>This line should be last.</p>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>Switch</button><p>Another first line</p><p>second</p><p>This line should be last.</p>');
	}
});
