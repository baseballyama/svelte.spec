let s = $state(0);
let d = $derived(s * 2);

export function reset() {
	s = 0;
}

export function increment() {
	s += 1;
}

export function get() {
	return d;
}
