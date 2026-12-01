<script>
	let p = $state(Promise.resolve(1));
</script>

{#await p then v}
	<button onclick={() => (v = 2)}>{v}</button>
{/await}
