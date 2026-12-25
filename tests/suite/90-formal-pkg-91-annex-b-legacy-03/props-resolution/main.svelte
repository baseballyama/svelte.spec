<script>
	const own = $$props.a;
	const rest = $$restProps.b;
</script>

<p>{own}</p>
<p>{rest}</p>
<p>{$$props.a}</p>
{#each [{ b: 'inner' }] as $$restProps}
	<p>{$$restProps.b}</p>
	<p>{$$props.b}</p>
{/each}
