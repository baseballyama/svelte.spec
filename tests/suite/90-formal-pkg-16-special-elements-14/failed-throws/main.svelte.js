import { render } from 'svelte/server';
import { log, name, reset, transform } from './lib.js';
import P0 from './P0.svelte';
import P1 from './P1.svelte';
import P2 from './P2.svelte';
import P3 from './P3.svelte';

const programs = [P0, P1, P2, P3];
const text = (html) => html.replace(/<!--.*?-->/gs, '');

/** Renders a program and reads (`sync`) or awaits (`async`) the result. */
export async function run(program, mode, table) {
	reset();
	let result;
	try {
		const rendered = render(programs[program], { transformError: transform(table) });
		const never = mode === 'async' && table?.some((r) => r[2]?.[2] === null) && new Promise((f) => setTimeout(f, 20));
		const { head, body } = mode === 'sync' ? rendered : ((await (never ? Promise.race([rendered, never]) : rendered)) ?? {});
		result = body === undefined ? { never: true } : { head: text(head), body: text(body) };
	} catch (e) {
		result = { threw: name(e) };
	}
	return { log: log.slice(), ...result };
}
