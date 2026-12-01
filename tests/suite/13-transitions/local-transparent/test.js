import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.intro.local', 'transition.outro.local', 'transition.intro.local.transparent'],
	description: 'Elements of child components, snippets, dynamic components, svelte:element and svelte:boundary are directly in the enclosing branch; nested scoping blocks are not',
	kind: 'runtime',
	html: '<button>show</button><button>dynamic</button><button>tag</button>',

	test({ target, assert, flushSync, logs }) {
		const [show, dynamic, tag] = target.querySelectorAll('button');
		const step = (/** @type {HTMLElement} */ button) => {
			logs.length = 0;
			button.click();
			flushSync();
			return [...logs].sort();
		};

		const all = ['boundary', 'child', 'direct', 'dynamic', 'element', 'snippet'];
		assert.deepEqual(step(show), all.map((n) => `${n} both`));
		assert.deepEqual(step(dynamic), ['dynamic both', 'dynamic other both']);
		assert.deepEqual(step(tag), ['element both']);
		assert.deepEqual(step(tag), ['element both']);
		assert.deepEqual(step(show), ['boundary both', 'child both', 'direct both', 'dynamic other both', 'element both', 'snippet both']);
	}
});
