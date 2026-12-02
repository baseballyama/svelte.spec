<svelte:options customElement="ce-t-attr-change-legacy" />

<script>
	export let name = 'fallback';
	$: upper = String(name).toUpperCase();
</script>

<p>{upper}</p>
