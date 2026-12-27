import Old from './Old.svelte';

let count = $state(0);
let double = $derived(count * 2);
export const copy = [count, count, double, () => count];

export function make(target) {
	class A {}
	class B {}
	count += 1;
	let local = $state(1);
	new Old({ target });
	new Old({ target });
	return [new (class {})(), new (class {})(), A, B, local];
}
