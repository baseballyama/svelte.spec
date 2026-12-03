import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/bind-this-order (extended with an intro on mount)
export default defineTest({
	spec: ['transition.params.bind-this', 'transition.params.lazy'],
	description: 'The parameters of the first intro of an element may read the element through its own bind:this, which is assigned before they are evaluated, on mount and when a block adds the element',
	kind: 'runtime',
	html: '<button>toggle</button><header>top</header>',

	test({ target, assert, flushSync, logs, mode }) {
		// hydrate plays no intro by default
		assert.deepEqual(logs, mode === 'client' ? ['HEADER true 0'] : []);
		target.querySelector('button')?.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><header>top</header><nav>hello</nav>');
		assert.deepEqual(logs.at(-1), 'NAV true 0');
	}
});
