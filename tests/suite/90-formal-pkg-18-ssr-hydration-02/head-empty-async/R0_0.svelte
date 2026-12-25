<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	let v0 = $state('y');
	onDestroy(() => {
		undefined;
	});
</script>

<b>{'x'}</b>{#if undefined}<C1 />{/if}<C2 />
