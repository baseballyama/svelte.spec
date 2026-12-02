import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.syntax', 'legacy.on.element'],
	description: 'An on: directive on svelte:element adds the listener to the element, also after the element is re-created with another tag',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>0</button><button>swap</button>',
	test({ target, assert, flushSync }) {
		const [el, swap] = target.querySelectorAll('button');
		el.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>swap</button>');
		swap.click();
		flushSync();
		target.querySelector('a').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<a>2</a><button>swap</button>');
	}
});
