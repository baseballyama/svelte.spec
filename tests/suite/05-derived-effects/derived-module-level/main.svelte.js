let n = $state(1);
let computed = 0;
const d = $derived.by(() => {
	computed++;
	return n * 2;
});

export function get() {
	return d;
}

export function inc() {
	n++;
}

export function count() {
	return computed;
}
