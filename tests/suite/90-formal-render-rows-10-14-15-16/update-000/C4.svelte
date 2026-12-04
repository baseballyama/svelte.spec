<script>
	import { onMount, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.0.0.1 0');
	});
	setContext('b', 8);
	onMount(() => {
		console.log('run 0.0.0.1 2');
		return () => console.log('teardown 0.0.0.1 2 ' + (document.getElementById('m0.0.0.1') !== null));
	});
</script>

<i id="m0.0.0.1"></i>
