<svelte:options runes customElement={null} />

<script>
	import { hasContext, onMount } from 'svelte';
	import C2_0_0 from './C2_0_0.svelte';

	onMount(() => { console.log('run 2.0#0'); return () => console.log('teardown 2.0#0'); });
	$effect(() => { console.log('run 2.0#1'); return () => console.log('teardown 2.0#1'); });
	console.log('had 2.0#2' + ' ' + hasContext('j'));
	console.log('init 2.0#3');
</script>

<C2_0_0 />
