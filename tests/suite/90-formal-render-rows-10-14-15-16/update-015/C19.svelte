<script>
	import { onMount, setContext } from 'svelte';
	setContext('b', 9);
	onMount(() => {
		console.log('run 0.2.0.1 1');
	});
</script>

<i id="m0.2.0.1"></i>
