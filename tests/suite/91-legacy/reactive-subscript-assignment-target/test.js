import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dependencies'],
	description: 'A reactive statement that assigns a computed member of a binding depends on the bindings it reads, not on the assigned object (ported from runtime-legacy/reactive-values-subscript-assignment)',
	kind: 'runtime',
	html: '<button>hello</button><button>world</button><button>off</button><p>{}</p>',
	test({ target, assert, flushSync }) {
		const [hello, world, off] = target.querySelectorAll('button');
		hello.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '{"hello":true}');
		world.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '{"hello":true,"world":true}');
		off.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '{"hello":true,"world":true}');
	}
});
