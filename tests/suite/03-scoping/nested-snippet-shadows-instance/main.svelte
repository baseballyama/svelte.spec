<script>
	let s = 1;
</script>

<div>
	{#snippet s()}a{/snippet}
	{@render s()}
</div>
<p>{s}</p>
