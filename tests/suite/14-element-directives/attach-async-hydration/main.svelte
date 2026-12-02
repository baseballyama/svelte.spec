<script>
	import Outer from './Outer.svelte';
	import Inner from './Inner.svelte';
	import Spread from './Spread.svelte';
	import Trigger from './Trigger.svelte';

	const data = $derived(await Promise.resolve(['a', 'b']));
	let trigger = $state();
</script>

<Outer>
	<Inner {@attach trigger?.action}>
		foo
	</Inner>
	<Spread {@attach trigger?.action}>
		bar
	</Spread>
</Outer>

<Trigger bind:this={trigger} />
