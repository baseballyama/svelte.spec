import { defineTest } from '#harness';

export default defineTest({
	spec: ['style.shorthand', 'style.server'],
	description: 'A shorthand style: directive whose name is a derived uses the value of the derived, with and without a spread attribute (expected failure in server mode: the reference serializes the getter function of the derived)',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<p style="color: red;">a</p><p id="b" style="color: red;">b</p>'
});
