<svelte:options runes customElement={null} />

<script>
	import { onMount } from 'svelte';

	$effect.pre(() => console.log('init 1#0'));
	onMount(() => { console.log('run 1#1'); return () => console.log('teardown 1#1'); });
	$effect.pre(() => console.log('init 1#2'));
</script>


