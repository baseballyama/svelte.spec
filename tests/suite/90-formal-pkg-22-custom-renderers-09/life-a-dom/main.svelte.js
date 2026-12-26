import Component from './Root.svelte';
import a from './a.js';
import wrapper from './wrapper.js';
import z from './z.js';
import { run } from './record.js';

function propsOf(values) {
	const props = $state(values);
	return props;
}

const program = { Component, renderers: { dom: null, a, wrapper, z }, propsOf };
export async function test(t, runs) {
	for (const [options, steps, context] of runs) await run(t, program, options, steps, context);
}
