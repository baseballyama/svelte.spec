import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.static', 'component.dynamic.reactive'],
	description: 'A component element named by a variable of a declaration tag without a rune is static: neither a change of the state that its initializer read nor a later assignment switches the component; one named by a variable of a declaration tag with a rune is dynamic',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>swap</button><button>assign</button><div><p>A</p></div><div><p>A</p></div>',

	test({ target, assert, flushSync }) {
		const [swap, assign] = target.querySelectorAll('button');
		for (const button of [swap, assign]) {
			button.click();
			flushSync();
			assert.htmlEqual(
				target.innerHTML,
				'<button>swap</button><button>assign</button><div><p>A</p></div><div><p>B</p></div>'
			);
		}
	}
});
