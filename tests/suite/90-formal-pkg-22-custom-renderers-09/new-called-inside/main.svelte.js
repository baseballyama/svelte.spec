import Component from './Root.svelte';
import Outer_a from './Outer_a.svelte';
import Outer_dom from './Outer_dom.svelte';
import Outer_z from './Outer_z.svelte';
import a from './a.js';
import z from './z.js';
import { run } from './record.js';

function propsOf(values) {
	const props = $state(values);
	return props;
}

const program = { Component, renderers: { dom: null, a, z }, propsOf, Outer: { a: Outer_a, dom: Outer_dom, z: Outer_z } };
export async function test(t, runs) {
	for (const [options, steps, context] of runs) await run(t, program, options, steps, context);
}
