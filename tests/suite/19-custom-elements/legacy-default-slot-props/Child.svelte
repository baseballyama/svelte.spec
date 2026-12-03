<svelte:options customElement="ce-t-legacy-default-slot-props" />

<script>
	export let name;
</script>

<p>{name} {JSON.stringify(Object.keys($$props))} {JSON.stringify(Object.keys($$restProps))} {typeof $$props.children} {JSON.stringify(Object.keys($$slots))}</p>
<slot />
