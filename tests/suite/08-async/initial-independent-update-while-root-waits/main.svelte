<script>
	let a = $state(0);
	let n = $state(0);

	let pending = [];

	function load(value) {
		return new Promise((resolve) => pending.push(() => resolve(value)));
	}

	export function set_n(value) {
		n = value;
	}
	export function set_a(value) {
		a = value;
	}
	export function settle() {
		for (const resolve of pending.splice(0)) resolve();
	}

	$effect(() => console.log(`effect ${n}`));
</script>

<p>{a} {n} {await load(a)}</p>
