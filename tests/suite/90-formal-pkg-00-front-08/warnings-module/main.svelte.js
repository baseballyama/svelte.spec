import Old from './Old.svelte';

let count = $state(0);
export const copy = { count };

export function make(target) {
	class A {}
	count += 1;
	new Old({ target });
	return new (class {})() && A;
}
