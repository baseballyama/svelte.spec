<svelte:options customElement="ce-t-data-svelte-element" />

<script>
	let { obj, flag = true, fn } = $props();
</script>

<p>{obj?.a} {typeof flag} {flag} {typeof fn}</p>
