<script>
	export var x = $state({ n: 1 });
</script>

{#if true}<p><input bind:value={x} /></p>{/if}
