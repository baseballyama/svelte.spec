<script>
	let value = $state('a');
</script>

<input VALUE="b" bind:value />

<style>
	[value="b"] { color: red; }
	[value="q"] { color: red; }
</style>
