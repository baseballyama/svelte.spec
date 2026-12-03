<script>
	import { onMount, setContext } from 'svelte';
	$effect(() => {
		console.log('run 1.0.0.1.0.1 0');
	});
	onMount(() => {
		console.log('run 1.0.0.1.0.1 1');
		return () => console.log('teardown 1.0.0.1.0.1 1 ' + (document.getElementById('m1.0.0.1.0.1') !== null));
	});
	setContext('a', 9);
	onMount(() => {
		console.log('run 1.0.0.1.0.1 3');
		return () => console.log('teardown 1.0.0.1.0.1 3 ' + (document.getElementById('m1.0.0.1.0.1') !== null));
	});
</script>

<i id="m1.0.0.1.0.1"></i>
