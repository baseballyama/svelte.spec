import { asClassComponent } from 'svelte/legacy';
import Comp from './Comp.svelte';

export const Ctor = asClassComponent(Comp);

export function bad_csp() {
	Ctor.render({}, { csp: { hash: true, nonce: 'abc' } });
}
