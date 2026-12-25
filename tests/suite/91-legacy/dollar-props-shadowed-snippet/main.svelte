<script>
	export let a;
</script>

{#snippet s($$props)}<p>{$$props.a}</p>{/snippet}
{@render s({ a: 'inner' })}
<p>{a}</p>
