import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.destructure'],
	description: 'A let: directive destructures nested object and array patterns',
	kind: 'runtime',
	html: '1 2 3'
});
