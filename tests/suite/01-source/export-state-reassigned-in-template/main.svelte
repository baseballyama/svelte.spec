<script module>
	let a = $state(0);
	export { a };
</script>

<button onclick={() => (a = 1)}>x</button>
