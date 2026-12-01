<script>
	let x = 0;
	let out = 'none';
	$: {
		out = 'start';
		if (x > 0) break $;
		out = 'end';
	}
</script>

<button on:click={() => x++}>{out}</button>
