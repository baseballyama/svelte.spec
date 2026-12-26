<script>
	import Inner from './Inner.svelte';
	let { v } = $props();
</script>

<p title={v('a')}>{v('b')}</p><svelte:window onresize={v('w1')} bind:scrollY={() => v('w2'), () => v('w2 set')} bind:online={() => v('w3'), () => v('w3 set')} use:act={v('w4')} {@attach v('w5')} /><Inner {v} />
