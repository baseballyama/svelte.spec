<script>
	let text = $state('a');
	let hidden = $state('a');
</script>

<input bind:value={text} />
<input type="hidden" bind:value={hidden} />
<button onclick={() => (text = hidden = 'b')}>b</button>
