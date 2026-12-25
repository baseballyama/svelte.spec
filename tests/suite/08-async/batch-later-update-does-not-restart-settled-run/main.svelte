<script>
	let a = $state(0);
	let b = $state(0);
	const sum = $derived(a + b);

	let pending = [];
	export const calls = [];

	function load(value) {
		calls.push(value);
		return new Promise((resolve) => pending.push({ value, resolve }));
	}

	export function set_a(value) {
		a = value;
	}
	export function set_b(value) {
		b = value;
	}
	export function settle(value) {
		const settled = pending.filter((p) => p.value === value);
		pending = pending.filter((p) => p.value !== value);
		for (const p of settled) p.resolve(value);
	}
</script>

<p>{a} {b} {await load(sum)}</p>
