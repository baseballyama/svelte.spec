<script>
	import { hydratable } from 'svelte';
	import Child from './Child.svelte';
	hydratable('k', () => 1);
	try {
		hydratable('s', () => Symbol('s'));
		console.log('no throw');
	} catch {
		console.log('threw');
	}
</script>

<svelte:boundary>
	<Child />
	{#snippet failed(e)}<p>failed {e}</p>{/snippet}
</svelte:boundary>
