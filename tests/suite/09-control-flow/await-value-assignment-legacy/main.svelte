<script>
	let p = Promise.resolve(1);
</script>

{#await p then v}<button on:click={() => (v = 2)}>{v}</button>{/await}
