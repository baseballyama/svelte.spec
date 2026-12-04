<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 2.0.0.0.1 0');
	});
	setContext('b', 6);
</script>

<i id="m2.0.0.0.1"></i>
