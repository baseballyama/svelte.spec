<svelte:options runes customElement={null} />

<script>
	import { getContext, setContext } from 'svelte';
	import C0_0 from './C0_0.svelte';
	import C0_1 from './C0_1.svelte';

	setContext('k', 8);
	console.log('got 0#1' + ' ' + (getContext('k') ?? 'none'));
</script>

<C0_0 /><C0_1 />
