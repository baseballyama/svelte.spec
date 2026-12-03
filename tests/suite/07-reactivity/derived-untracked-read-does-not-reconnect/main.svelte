<script>
	import { untrack } from 'svelte';
	let source = $state.raw({ n: 1, items: [1] });
	const data = $derived(source);
	const items = $derived(data.items);
	const count = $derived(Math.max(1, items.length));
	const snapshot = $derived({ n: data.n, count });
	let show = $state(true);
	let trigger = $state(0);

	$effect.pre(() => {
		trigger;
		const seen = untrack(() => snapshot);
		console.log('seen ' + seen.n + ' ' + seen.count);
	});
</script>

<button onclick={() => (show = !show)}>show</button>
<button onclick={() => (source = { n: 2, items: [1, 2] })}>two</button>
<button onclick={() => trigger++}>trigger</button>
<button onclick={() => (source = { n: 3, items: [1] })}>three</button>
{#if show}<p>{snapshot.count}</p>{/if}
