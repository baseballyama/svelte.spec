<svelte:options runes />

<script>
	import { getContext, onDestroy } from 'svelte';
	import { t, fail } from './h.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';

	onDestroy(() => {
		(t('root', undefined), fail('second'));
	});
	onDestroy(() => {
		(t('root 2', undefined), getContext('k'));
	});
</script>

<C3 /><C4 />{'x'}
