<script module>
	let x = $state({ n: 1 });
	export { x as y };
</script>

{#if true}<p><input bind:value={x} /></p>{/if}
