<svelte:options customElement={{ props: { camelProp: {}, other: { attribute: 'data-other' }, extra: {} } }} />

<script>
	let { a, camelProp, 'b-az': baz, other, ...rest } = $props();
</script>

<p>{a} {camelProp} {baz} {other} {rest.extra}</p>
