<svelte:options customElement="ce-t-valueless-widget" />

<script>
	export let items = [];
	export let flag1 = false;
	export let flag2 = false;
</script>

<p>{items.join(',')}</p>
<p>{flag1} {typeof flag1}</p>
<p>{flag2} {typeof flag2}</p>
