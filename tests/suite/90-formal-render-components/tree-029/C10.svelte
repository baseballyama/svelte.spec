<script>
	import { onMount, setContext } from 'svelte';
	$effect(() => {
		console.log('run 1.1.0.0.1.0 0');
	});
	onMount(() => {
		console.log('run 1.1.0.0.1.0 1');
		return () => console.log('teardown 1.1.0.0.1.0 1 ' + (document.getElementById('m1.1.0.0.1.0') !== null));
	});
	$effect(() => {
		console.log('run 1.1.0.0.1.0 2');
		return () => console.log('teardown 1.1.0.0.1.0 2 ' + (document.getElementById('m1.1.0.0.1.0') !== null));
	});
	setContext('a', 9);
</script>

<i id="m1.1.0.0.1.0"></i>
