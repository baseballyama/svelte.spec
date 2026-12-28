import { mount, fork, hydratable } from 'svelte';
import { asClassComponent } from 'svelte/legacy';
import { render } from 'svelte/server';
import { code, late } from './code.js';
import Empty from './Empty.svelte';
import Value from './Value.svelte';
import Clobbering from './Clobbering.svelte';
import Fail5 from './Fail5.svelte';
import Fail6 from './Fail6.svelte';

const Legacy = asClassComponent(Empty);
/** @param {any} C */
const mounted = (C) => code(() => render(C).body);
export async function all() {
	const codes = {};
	codes['component.mount.server'] = code(() => mount(Empty, {}));
	codes['async.fork.server'] = code(() => fork(() => {}));
	codes['api.render.id-prefix-invalid'] = code(() => render(Empty, { idPrefix: 'a--b' }).body);
	codes['api.render.csp-invalid'] = code(() => render(Empty, { csp: { hash: true, nonce: 'n' } }));
	codes['legacy.api.render.options'] = code(() => Legacy.render({}, { csp: { hash: true, nonce: 'n' } }));
	codes['svelte-element.server.invalid-tag'] = mounted(Fail5);
	codes['async.ssr.sync-invalid'] = mounted(Fail6);
	codes['api.render.html-deprecated'] = await late(async () => (await render(Empty)).html);
	codes['api.hydratable.server.context'] = code(() => hydratable('k', () => 1));
	codes['api.hydratable.server.clobbering'] = await late(() => render(Clobbering));
	codes['api.hydratable.server.rejected'] = await late(() => render(Value, { props: { value: () => ({ p: Promise.reject(new Error('x')) }) } }));
	codes['api.hydratable.server.unserializable-promise'] = await late(() => render(Value, { props: { value: () => ({ p: Promise.resolve(() => {}) }) } }));
	return codes;
}
