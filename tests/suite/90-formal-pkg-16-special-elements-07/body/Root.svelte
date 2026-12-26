<script>
	import Inner from './Inner.svelte';
	let { v } = $props();
</script>

<p title={v('a')}>{v('b')}</p><svelte:body onmouseenter={v('b1')} use:act={v('b2')} {@attach v('b3')} /><Inner {v} />
