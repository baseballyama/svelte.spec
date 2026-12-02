<script>
	import LegacyChild from './LegacyChild.svelte';
	import RunesChild from './RunesChild.svelte';
</script>

<LegacyChild title="l" onclick={() => console.log('legacy onclick')} onping={() => console.log('legacy onping')} />
<RunesChild title="r" onclick={() => console.log('runes onclick')} onclickcapture={() => console.log('runes capture')} />
