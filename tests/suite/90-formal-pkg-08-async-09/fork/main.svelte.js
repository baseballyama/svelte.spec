import { getAbortSignal } from 'svelte';
import { render } from 'svelte/server';
import { api, code } from './api.js';
import P0 from './P0.svelte';
import P1 from './P1.svelte';
import P2 from './P2.svelte';
import P3 from './P3.svelte';
import P4 from './P4.svelte';
import P5 from './P5.svelte';
import P6 from './P6.svelte';
import P7 from './P7.svelte';

export { api };

const programs = [
	[P0, { x0: 1 }],
	[P1, { x0: 1 }],
	[P2, {}],
	[P3, {}],
	[P4, {}],
	[P5, {}],
	[P6, {}],
	[P7, {}]
];
const transforms = {
	value: (e) => 'T' + code(e),
	throw: (e) => { throw 'X' + code(e); }
};
let renders = 0;

/** Calls render() for a program, and records how the use of the result ends. */
function start(n, transform, use) {
	const r = renders++;
	const [component, props] = programs[n];
	const result = render(component, { props: { ...props, r, s: r }, transformError: transforms[transform] });
	use(
		result,
		(body) => api.log.push(['ended', r, body.replace(/<!--.*?-->/g, '')]),
		(e) => api.log.push(['failed', r, code(e)])
	);
}

export function input({ read, await: awaited, transform, settle, reject, outside }) {
	if (read !== undefined) {
		start(read, transform, (result, ended, failed) => {
			let body;
			try { body = result.body; } catch (e) { return failed(e); }
			ended(body);
		});
	}
	if (awaited !== undefined) start(awaited, transform, (result, ended, failed) => result.then((r) => ended(r.body), failed));
	if (settle) api.resolve(...settle);
	if (reject) api.reject(...reject);
	if (outside) api.signal(null, getAbortSignal());
}
