<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.1.0.0.0 0');
	});
	$effect(() => {
		console.log('run 1.1.0.0.0 1');
	});
	setContext('b', 1);
	$effect(() => {
		console.log('run 1.1.0.0.0 3');
		return () => console.log('teardown 1.1.0.0.0 3 ' + (document.getElementById('m1.1.0.0.0') !== null));
	});
</script>

<i id="m1.1.0.0.0"></i>
