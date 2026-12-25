<script module>
	let s = $state(1);
	export { s };
</script>

<button onclick={() => (s += 1)}>a</button>
