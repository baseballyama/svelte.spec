<script>
	function f() {}
	let items = $state([1]);
	let p = Promise.resolve(1);
</script>

{#each items as item (item)}
	<li animate:f={{ x: async () => await p }}>{item}</li>
{/each}
