<script>
	import { fromAction } from 'svelte/attachments';
	let count = $state(0);
	let show = $state(true);
	const results = [undefined, null, {}, { update: 0, destroy: '' }];
	const actions = results.map((r, i) => (node, v) => {
		console.log('action ' + i + ' ' + v);
		return r;
	});
</script>

<button onclick={() => count++}>count</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}
	{#each actions as action}
		<p {@attach fromAction(action, () => count)}></p>
	{/each}
{/if}
