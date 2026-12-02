import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.get', 'bind.component.set'],
	description: 'A legacy-mode parent may bind props of a runes-mode child: assignments and mutations of the bound prop by the child update the parent (from the Svelte test binding-interop)',
	kind: 'runtime',
	html: '<p>foo</p><button>foo</button><p>foo</p><button>foo</button>',

	test({ target, assert, flushSync }) {
		for (const button of target.querySelectorAll('button')) {
			button.click();
			flushSync();
		}
		assert.htmlEqual(target.innerHTML, '<p>bar</p><button>bar</button><p>bar</p><button>bar</button>');
	}
});
