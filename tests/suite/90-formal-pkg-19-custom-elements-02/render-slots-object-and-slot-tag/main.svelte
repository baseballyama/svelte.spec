<svelte:options customElement="ce-f-p1902-static" />
<script>
	export let a;
	const b = $$slots.b;
</script>

<slot />{b}
{@render a?.()}
