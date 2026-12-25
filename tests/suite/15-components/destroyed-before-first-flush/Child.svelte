<script>
	import { onMount, onDestroy } from 'svelte';
	onMount(() => {
		console.log('onMount');
		return () => console.log('onMount cleanup');
	});
	onDestroy(() => console.log('onDestroy'));
	$effect(() => {
		console.log('effect');
		return () => console.log('effect teardown');
	});
	$effect.pre(() => {
		console.log('pre');
		return () => console.log('pre teardown');
	});
</script>

<p>child</p>
