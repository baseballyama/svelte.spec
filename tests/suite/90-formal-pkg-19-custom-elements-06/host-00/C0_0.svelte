<svelte:options runes customElement={null} />

<script>
	import { hasContext, onMount, setContext } from 'svelte';
	import C0_0_0 from './C0_0_0.svelte';

	setContext('k', 8);
	console.log('had 0.0#1' + ' ' + hasContext('j'));
	onMount(() => { console.log('run 0.0#2'); return () => console.log('teardown 0.0#2'); });
	setContext('k', 7);
</script>

<C0_0_0 />
