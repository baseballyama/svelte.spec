<script>
	let state = $state('z');
</script>

<input title="a" bind:value={state} />
<p>x</p>
<input bind:value={state} VALUE="a" title="b" />

<style>
	input[title="z"] { color: red; }
	input[checked] { color: red; }
	p[value] { color: red; }
	input#z { color: red; }
</style>
