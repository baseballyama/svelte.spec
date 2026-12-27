<script>
	import Field from './Field.svelte';

	let v = $state(undefined);
	let given = $state('given');
	let o = $state({ k: undefined });
</script>

<p title={v}>{v}{given}{o.k}</p><Field bind:value={v}></Field><Field bind:value={given}></Field><Field bind:value={o.k}></Field><svelte:head><meta name={v} /></svelte:head>
