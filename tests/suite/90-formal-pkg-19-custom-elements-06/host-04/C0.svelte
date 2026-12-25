<svelte:options runes customElement={null} />

<script>
	import { hasContext, onMount } from 'svelte';
	import C0_0 from './C0_0.svelte';
	import C0_1 from './C0_1.svelte';

	console.log('had 0#0' + ' ' + hasContext('j'));
	onMount(() => { console.log('run 0#1'); return () => console.log('teardown 0#1'); });
</script>

<C0_0 /><C0_1 />
