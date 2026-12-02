import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.array.methods"],
	description: "Sorting an array state proxy inside an effect that depends on it settles and re-runs when an element is pushed (port of runtime-runes/array-sort-in-effect; the server does not run effects)",
	kind: 'runtime',
	html: '<button>add item</button><p>0</p><p>50</p><p>100</p>',
	ssrHtml: '<button>add item</button><p>100</p><p>0</p><p>50</p>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add item</button><p>0</p><p>20</p><p>50</p><p>100</p>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add item</button><p>0</p><p>20</p><p>50</p><p>80</p><p>100</p>');
	}
});
