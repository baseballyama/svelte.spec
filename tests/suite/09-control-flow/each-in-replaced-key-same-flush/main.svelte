<script>
	let text = $state('a');
	let suffix = $state('a');
	let key = $state('a');

	$effect(() => {
		suffix = text;
	});
	$effect(() => {
		key = text;
	});
</script>

<button onclick={() => (text += 'b')}>add</button>

{#key key}
	{#each [...key, suffix.length] as entry}
		<p>{entry}</p>
	{/each}
{/key}
