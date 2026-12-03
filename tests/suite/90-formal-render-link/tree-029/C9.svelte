<script>
	import { onMount, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.0.1.0.1 0');
		return () => console.log('teardown 0.0.1.0.1 0 ' + (document.getElementById('m0.0.1.0.1') !== null));
	});
	onMount(() => {
		console.log('run 0.0.1.0.1 1');
	});
	$effect(() => {
		console.log('run 0.0.1.0.1 2');
	});
	onMount(() => {
		console.log('run 0.0.1.0.1 3');
	});
	setContext('a', 4);
</script>

<i id="m0.0.1.0.1"></i>
