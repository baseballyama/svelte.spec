<svelte:options runes customElement={null} />

<script>
	import { onMount } from 'svelte';
	import C1_1_0 from './C1_1_0.svelte';
	import C1_1_1 from './C1_1_1.svelte';

	onMount(() => { console.log('run 1.1#0'); });
	$effect(() => { console.log('run 1.1#1'); });
</script>

<C1_1_0 /><C1_1_1 />
