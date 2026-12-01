import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.element.is-static'],
	description: 'A static `is` attribute creates a customized built-in element, which is upgraded, also on an element with a spread attribute',
	kind: 'runtime',
	html: '<button is="x-is-static" data-upgraded="yes">a</button><button is="x-is-static" title="t" data-upgraded="yes">b</button>',
	ssrHtml: '<button is="x-is-static">a</button><button is="x-is-static" title="t">b</button>',
	test: ({ target, assert, window }) => {
		const XIsStatic = window.customElements.get('x-is-static');
		for (const button of target.querySelectorAll('button')) {
			assert.equal(button.dataset.upgraded, 'yes');
			assert.ok(button instanceof XIsStatic);
		}
	}
});
