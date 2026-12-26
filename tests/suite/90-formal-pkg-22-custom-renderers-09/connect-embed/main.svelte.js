import Component from './Root.svelte';
import bare from './bare.js';
import embed from './embed.js';
import host from './host.js';
import { run } from './record.js';

function propsOf(values) {
	const props = $state(values);
	return props;
}

const program = { Component, renderers: { dom: null, bare, embed, host }, propsOf };
export async function test(t, runs) {
	for (const [options, steps, context] of runs) await run(t, program, options, steps, context);
}
