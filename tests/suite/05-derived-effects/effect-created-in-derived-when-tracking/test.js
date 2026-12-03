import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.owned-derived', 'effect.tracking'],
	description: 'A function called by a derived that sees $effect.tracking() true creates an effect owned by the derived; the effect runs and its write is reflected, whatever order the conditions of the reading block become true in (svelte sample effect-active-derived). Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>toggle outer</button><button>toggle inner</button><button>reset</button>',
	test({ assert, target, flushSync }) {
		const [outer, inner, reset] = target.querySelectorAll('button');
		const expected = '<button>toggle outer</button><button>toggle inner</button><button>reset</button><p>v is true</p>';
		flushSync(() => outer.click());
		flushSync(() => inner.click());
		assert.htmlEqual(target.innerHTML, expected);
		flushSync(() => reset.click());
		flushSync(() => inner.click());
		flushSync(() => outer.click());
		assert.htmlEqual(target.innerHTML, expected);
	}
});
