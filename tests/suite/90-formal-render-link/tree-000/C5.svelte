<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0.0.0.2 0');
		return () => console.log('teardown 0.0.0.0.0.2 0 ' + (document.getElementById('m0.0.0.0.0.2') !== null));
	});
	setContext('b', 1);
	$effect(() => {
		console.log('run 0.0.0.0.0.2 2');
	});
	setContext('a', 2);
	onMount(() => {
		console.log('run 0.0.0.0.0.2 4');
		return () => console.log('teardown 0.0.0.0.0.2 4 ' + (document.getElementById('m0.0.0.0.0.2') !== null));
	});
</script>

<i id="m0.0.0.0.0.2"></i>
