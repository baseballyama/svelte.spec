<script module>
	export let count = $state(0);
	export function increment() {
		count += 1;
	}
</script>

<p>{count}</p>
