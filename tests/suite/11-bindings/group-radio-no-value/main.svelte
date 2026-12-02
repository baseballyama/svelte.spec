<script>
	let v = $state();
	let w = $state('x');
</script>

<input type="radio" bind:group={v} />
<input type="radio" name="w" bind:group={w} />
<input type="radio" name="w" bind:group={w} value="x" />
<output>{String(v)} {String(w)}</output>
