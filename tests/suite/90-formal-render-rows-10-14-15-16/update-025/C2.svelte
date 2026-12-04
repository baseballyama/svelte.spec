<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.0 0');
	});
	$effect(() => {
		console.log('run 1.0 1');
	});
	setContext('c', 4);
</script>

<i id="m1.0"></i>
