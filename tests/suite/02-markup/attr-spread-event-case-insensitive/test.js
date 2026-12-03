import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.event-not-attribute', 'attr.server.spread'],
	description: 'Spread properties whose names start with `on` in any case are neither set nor serialized, on HTML, SVG, MathML and custom elements',
	kind: 'runtime',
	html: '<button id="a">click</button> <svg id="a"></svg> <math id="a"></math> <my-element id="a"></my-element>',
	test: ({ target, assert }) => {
		for (const el of target.querySelectorAll('button, svg, math, my-element')) {
			assert.deepEqual([...el.attributes].map((a) => a.name), ['id'], el.nodeName);
		}
	}
});
