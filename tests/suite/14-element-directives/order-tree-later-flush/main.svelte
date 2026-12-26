<script>
	let items = $state([1]);
	let version = $state(1);

	const attach = (item, version) => () => console.log(`attach ${item} v${version}`);
</script>

<button onclick={() => { items = [1, 2]; version = 2; }}>change</button>

{#each items as item (item)}
	<i {@attach attach(item, version)}></i>
{/each}
