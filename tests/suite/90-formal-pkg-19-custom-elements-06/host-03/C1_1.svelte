<svelte:options runes customElement={null} />

<script>
	import { setContext } from 'svelte';
	import C1_1_0 from './C1_1_0.svelte';

	$effect(() => { console.log('run 1.1#0'); });
	setContext('k', 1);
</script>

<C1_1_0 />
