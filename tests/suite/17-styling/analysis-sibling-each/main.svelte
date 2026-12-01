<script>
	let items = $state([1, 2]);
</script>
{#each items as item}<span class="a">{item}</span><span class="b">{item}</span>{/each}
<style>
.b + .a { color: red; }
</style>
