<script module>
	export let x = $state({ n: 1 });
</script>

<input bind:value={x.n} />
