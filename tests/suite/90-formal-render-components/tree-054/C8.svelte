<script>
	import { onMount, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.0.1.1 0');
		return () => console.log('teardown 0.0.1.1 0 ' + (document.getElementById('m0.0.1.1') !== null));
	});
	setContext('b', 1);
	$effect(() => {
		console.log('run 0.0.1.1 2');
		return () => console.log('teardown 0.0.1.1 2 ' + (document.getElementById('m0.0.1.1') !== null));
	});
	onMount(() => {
		console.log('run 0.0.1.1 3');
		return () => console.log('teardown 0.0.1.1 3 ' + (document.getElementById('m0.0.1.1') !== null));
	});
</script>

<i id="m0.0.1.1"></i>
