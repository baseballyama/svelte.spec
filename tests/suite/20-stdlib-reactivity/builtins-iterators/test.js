import { defineTest } from '#harness';

const S = '[object Set Iterator]';
const M = '[object Map Iterator]';

export default defineTest({
	spec: ['lib.reactivity.builtins.iterators'],
	description: 'The iterators of SvelteSet and SvelteMap are built-in Set and Map iterators, as rendered by a template and by their prototype, in every mode (ported from runtime-runes/reactive-to-string)',
	kind: 'runtime',
	html: `<p>${S} ${S} ${S} ${S}</p><p>${S} ${S} ${S} ${S}</p><p>${M} ${M} ${M} ${M}</p><p>${M} ${M} ${M} ${M}</p><p>true true true true</p>`
});
