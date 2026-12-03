import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.derived-value', 'reactivity.inv.no-lost-updates'],
	description: 'A derived read after a short-circuiting guard is reconnected with its current value whenever the guard lets the expression read it again (ported from the signals test "deriveds update upon reconnection #2")',
	kind: 'runtime',
	html: '<button>c</button><button>a</button><button>b</button><button>reset</button><p>else</p>',
	test({ target, assert, flushSync }) {
		const [c, a, b, reset] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		const step = (button, expected) => {
			flushSync(() => button.click());
			assert.htmlEqual(p.innerHTML, expected);
		};
		step(c, 'if');
		step(a, 'else');
		step(reset, 'else');
		step(c, 'if');
		step(b, 'else');
		step(reset, 'else');
		step(c, 'if');
	}
});
