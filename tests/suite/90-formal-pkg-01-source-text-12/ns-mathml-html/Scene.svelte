<script>
	import Child from './Child.svelte';
	import Html from './Html.svelte';
	let { v, t } = $props();
</script><svelte:element this={t} definitionURL="u">{v}</svelte:element><Child t={t} /><Html t={t} />