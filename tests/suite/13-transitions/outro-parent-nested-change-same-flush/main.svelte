<script>
	import { fade } from 'svelte/transition';

	let item = $state({ duration: 100 });
	let hide = $state(false);
	let changed = $state(false);

	$effect(() => {
		if (hide) {
			item = { duration: 100 };
			changed = true;
		}
	});

	$effect(() => {
		if (hide) item = null;
	});
</script>

<button onclick={() => (hide = true)}>hide</button>
<button onclick={() => (item = { duration: 100 })}>show</button>

<output>
	{#if item}
		<div out:fade>
			{#key item.duration}
				<p in:fade={{ duration: item.duration }}>{#if changed}new{:else}old{/if}</p>
			{/key}
		</div>
	{/if}
</output>
