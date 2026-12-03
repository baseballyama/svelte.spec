import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.derived-value', 'reactivity.inv.no-lost-updates', 'reactivity.derived.pull'],
	description: 'A derived chain that a template expression reads only conditionally is up to date each time it is read again, after any number of disconnections and reconnections (ported from the signals test "deriveds update upon reconnection #1")',
	kind: 'runtime',
	html: '<button>a</button><button>b</button><p>false false false null</p>',
	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		const step = (button, expected) => {
			flushSync(() => button.click());
			assert.htmlEqual(p.innerHTML, expected);
		};
		step(a, 'true false true true');
		step(b, 'true true true true');
		step(a, 'false true false false');
		step(b, 'false false false null');
		step(a, 'true false true true');
		step(b, 'true true true true');
		step(a, 'false true false false');
		step(b, 'false false false null');
		step(b, 'false true false false');
	}
});
