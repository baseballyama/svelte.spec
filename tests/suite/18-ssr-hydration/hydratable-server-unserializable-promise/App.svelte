<script>
	import { hydratable } from 'svelte';
	import Child from './Child.svelte';
	try {
		hydratable('p', () => ({ p: Promise.resolve(() => 1) }));
		console.log('returned');
	} catch {
		console.log('threw');
	}
</script>

<svelte:boundary>
	<Child />
	{#snippet failed()}<p>boundary failed</p>{/snippet}
</svelte:boundary>
