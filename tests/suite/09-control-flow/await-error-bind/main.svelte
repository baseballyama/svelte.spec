<script>
	let p = $state(Promise.resolve(1));
</script>

{#await p}x{:catch e}<input bind:value={e} />{/await}
