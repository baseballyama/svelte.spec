import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.item.reactive'],
	description: 'Mutating an element through the collection and index, through the context, or through an accessor of the element updates the item content (svelte test each-mutation)',
	kind: 'runtime',
	html: '<button>foo</button><button>foo</button><button>FOO</button>',

	test({ target, assert, flushSync }) {
		for (const button of target.querySelectorAll('button')) {
			button.click();
			flushSync();
		}
		assert.htmlEqual(target.innerHTML, '<button>bar</button><button>bar</button><button>BAR</button>');
	}
});
