<script module>
	export let x = $state({ n: 1 });
</script>

<p bind:this={x}></p>
