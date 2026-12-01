export const counter = $state({ count: 0 });
const doubled = $derived(counter.count * 2);

export function getDoubled() {
	return doubled;
}

export function increment() {
	counter.count += 1;
}
