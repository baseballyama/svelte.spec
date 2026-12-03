<script>
	import { onMount, setContext } from 'svelte';
	console.log('init 0.1.0.1.1 0');
	setContext('b', 3);
	onMount(() => {
		console.log('run 0.1.0.1.1 2');
	});
</script>

<i id="m0.1.0.1.1"></i>
