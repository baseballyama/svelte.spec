<script>
	import { onMount, setContext } from 'svelte';
	console.log('init 0.0.1 0');
	setContext('b', 9);
	onMount(() => {
		console.log('run 0.0.1 2');
	});
</script>

<i id="m0.0.1"></i>
