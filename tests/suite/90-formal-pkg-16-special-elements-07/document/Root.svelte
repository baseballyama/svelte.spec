<script>
	import Inner from './Inner.svelte';
	let { v } = $props();
</script>

<p title={v('a')}>{v('b')}</p><svelte:document onvisibilitychange={v('d1')} bind:activeElement={() => v('d2'), () => v('d2 set')} use:act={v('d3')} {@attach v('d4')} /><Inner {v} />
