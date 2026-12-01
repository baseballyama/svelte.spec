export const count = $state({ n: 0 });
export let total = $state(0);
export function inc() {
	count.n += 1;
}
