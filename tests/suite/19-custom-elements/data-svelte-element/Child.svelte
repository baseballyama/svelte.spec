<svelte:options customElement="ce-t-data-svelte-element" />

<script>
	let { obj, flag = true, fn } = $props();
</script>

<p>{obj?.a} {flag} {typeof fn}</p>
