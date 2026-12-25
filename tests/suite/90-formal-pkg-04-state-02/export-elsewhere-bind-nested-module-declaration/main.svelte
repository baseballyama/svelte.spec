<script module>
	export let x = $state({ n: 1 });
</script>

{#if true}<p><input bind:value={x} /></p>{/if}
