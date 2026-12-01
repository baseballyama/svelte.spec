<svelte:options customElement="ce-t-legacy-rest" />

<script>
	export let name;
</script>

<p>{name} {JSON.stringify(Object.keys($$props))} {JSON.stringify($$restProps)} {JSON.stringify(Object.keys($$slots))}</p>
<slot name="a" />
