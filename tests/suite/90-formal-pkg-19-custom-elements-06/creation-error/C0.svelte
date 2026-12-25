<svelte:options runes customElement={null} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import C0_0 from './C0_0.svelte';

	onDestroy(() => console.log('teardown 0#0'));
	console.log('init 0#1');
	$effect(() => { console.log('run 0#2'); });
	onMount(() => { console.log('run 0#3'); });
</script>

<C0_0 />
