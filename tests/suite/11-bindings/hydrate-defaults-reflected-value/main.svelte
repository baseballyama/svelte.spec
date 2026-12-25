<script>
	let text = $state('a');
	let hidden = $state('a');
	let checked = $state(true);
	let group = $state(['a']);
</script>

<input bind:value={text} />
<input type="hidden" bind:value={hidden} />
<input type="checkbox" value="a" bind:checked />
<input type="checkbox" value="a" bind:group />
