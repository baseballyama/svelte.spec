<script module>
	let s = 'module';
</script>

<script>
	let n = $state(1);
	const kind = typeof s;
</script>

{#snippet s()}
	<p>snippet {n}</p>
{/snippet}

{@render s()}
<i>{kind}</i>
