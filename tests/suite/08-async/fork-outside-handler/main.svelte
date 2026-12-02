<script>
	let n = $state(0);

	export function set(value) {
		n = value;
	}

	export function get() {
		return n;
	}
</script>

<p>{n} {await Promise.resolve(n * 2)}</p>
