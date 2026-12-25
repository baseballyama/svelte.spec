<svelte:options runes />

<script>
	const o = $state({});
</script>

<svelte:window onclick={() => (o.w = {})} />
<svelte:document onclick={() => (o.d = {})} />
<svelte:body onclick={() => (o.b = {})} />
<button>x</button>
