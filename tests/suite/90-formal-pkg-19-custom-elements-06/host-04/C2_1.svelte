<svelte:options runes customElement={null} />

<script>
	import { getContext, onMount } from 'svelte';
	import C2_1_0 from './C2_1_0.svelte';

	onMount(() => { console.log('run 2.1#0'); return () => console.log('teardown 2.1#0'); });
	console.log('got 2.1#1' + ' ' + (getContext('k') ?? 'none'));
</script>

<C2_1_0 />
