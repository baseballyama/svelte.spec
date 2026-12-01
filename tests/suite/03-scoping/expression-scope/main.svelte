<script>
	let items = ['a'];
</script>

{#each items as item}
	<p title={item}>{item}{later}</p>
{/each}

<script module>
	let later = '!';
</script>
