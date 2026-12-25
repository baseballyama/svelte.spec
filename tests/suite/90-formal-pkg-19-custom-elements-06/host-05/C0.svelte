<svelte:options runes customElement={null} />

<script>
	import { onMount, setContext } from 'svelte';
	import C0_0 from './C0_0.svelte';

	onMount(() => { console.log('run 0#0'); return () => console.log('teardown 0#0'); });
	console.log('init 0#1');
	$effect(() => { console.log('run 0#2'); });
	setContext('j', 2);
</script>

<C0_0 />
