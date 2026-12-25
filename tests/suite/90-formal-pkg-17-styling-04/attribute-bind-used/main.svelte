<script>
	let state = $state('z');
</script>

<input title="a" bind:value={state} />
<p>x</p>
<input bind:value={state} VALUE="a" title="b" />

<style>
	input[value] { color: red; }
	input[value="q"] { color: red; }
	input[value^="q" s] { color: red; }
	input[title="a"][value~="q"] { color: red; }
	[title="b"][value="q"] { color: red; }
</style>
