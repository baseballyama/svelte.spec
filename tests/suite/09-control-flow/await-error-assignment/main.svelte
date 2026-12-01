<script>
	let p = $state(Promise.resolve(1));
</script>

{#await p}
	x
{:catch e}
	<button onclick={() => (e = 2)}>{e}</button>
{/await}
