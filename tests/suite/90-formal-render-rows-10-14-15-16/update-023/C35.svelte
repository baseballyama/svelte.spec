<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 2.2.1.0.0.0 0');
	});
	onMount(() => {
		console.log('run 2.2.1.0.0.0 1');
	});
	$effect(() => {
		console.log('run 2.2.1.0.0.0 2');
	});
	$effect(() => {
		console.log('run 2.2.1.0.0.0 3');
	});
	setContext('a', 3);
	$effect(() => {
		console.log('run 2.2.1.0.0.0 5');
		return () => console.log('teardown 2.2.1.0.0.0 5 ' + (document.getElementById('m2.2.1.0.0.0') !== null));
	});
</script>

<i id="m2.2.1.0.0.0"></i>
