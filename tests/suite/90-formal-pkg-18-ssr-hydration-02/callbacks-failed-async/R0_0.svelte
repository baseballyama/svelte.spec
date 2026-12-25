<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { t, fail } from './h.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	onDestroy(() => {
		t('root destroyed', undefined);
	});
</script>

<C1 />{fail('template')}<C2 />
