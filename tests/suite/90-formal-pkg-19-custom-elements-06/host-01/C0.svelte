<svelte:options runes customElement={null} />

<script>
	import { getContext, hasContext, onMount, setContext } from 'svelte';
	import C0_0 from './C0_0.svelte';

	setContext('k', 4);
	onMount(() => { console.log('run 0#1'); return () => console.log('teardown 0#1'); });
	console.log('got 0#2' + ' ' + (getContext('k') ?? 'none'));
	console.log('had 0#3' + ' ' + hasContext('j'));
</script>

<C0_0 />
