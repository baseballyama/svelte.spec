<script>
	import { onDestroy } from 'svelte';
	let el = $state();

	onDestroy(() => console.log('onDestroy', el?.tagName ?? String(el)));
	$effect(() => {
		const current = el;
		return () => console.log('teardown', current?.tagName ?? String(current), el?.tagName ?? String(el));
	});
</script>

<div bind:this={el}></div>
