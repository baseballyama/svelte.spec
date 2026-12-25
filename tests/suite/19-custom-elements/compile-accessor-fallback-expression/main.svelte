<script>
	let base = $state(1);
	let { a = 1, b = a + 1, c = base * 10 } = $props();

	export function inc() {
		base += 1;
	}
</script>

<p>{b} {c}</p>
