import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.value', 'props.fallback.undefined', 'props.rest.contents', 'props.server.fallback'],
	description: 'Props passed to mount, hydrate and render are read; an undefined or absent prop uses its fallback; other props are in the rest object (ported from runtime-runes/props)',
	kind: 'runtime',
	props: { foo: 'x', bar: 'z', default1: 1, default2: undefined },
	html: '<p>x 1 2 3 z</p>'
});
