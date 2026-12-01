<script>
	let c = 'outer';
</script>

{#if true}
	{@const c = 'inner'}
	<p>{c}</p>
	<div>
		{#if true}
			<p>{c}</p>
		{/if}
	</div>
{/if}
<p>{c}</p>
