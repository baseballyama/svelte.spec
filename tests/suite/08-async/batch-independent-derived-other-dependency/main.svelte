<script>
	let a = $state(0);
	let b = $state(0);
	const d = $derived(a ? a : b);

	const pending = new Map();

	function load(value) {
		return new Promise((resolve) => pending.set(value, () => resolve(value * 10)));
	}

	export function set_a(value) {
		a = value;
	}
	export function set_b(value) {
		b = value;
	}
	export function settle(value) {
		pending.get(value)();
	}
</script>

<p>{a} {b} {await load(d)}</p>
