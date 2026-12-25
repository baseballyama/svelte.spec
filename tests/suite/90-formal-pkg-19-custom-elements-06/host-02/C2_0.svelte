<svelte:options runes customElement={null} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import C2_0_0 from './C2_0_0.svelte';

	onDestroy(() => console.log('teardown 2.0#0'));
	$effect(() => { console.log('run 2.0#1'); });
	onMount(() => { console.log('run 2.0#2'); });
	console.log('init 2.0#3');
</script>

<C2_0_0 />
