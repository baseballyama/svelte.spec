<script>
	import { onMount, setContext } from 'svelte';
	setContext('b', 8);
	$effect(() => {
		console.log('run 0.0.0.0.0.1 1');
	});
	$effect(() => {
		console.log('run 0.0.0.0.0.1 2');
		return () => console.log('teardown 0.0.0.0.0.1 2 ' + (document.getElementById('m0.0.0.0.0.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.0.0.0.0.1 3');
	});
	onMount(() => {
		console.log('run 0.0.0.0.0.1 4');
		return () => console.log('teardown 0.0.0.0.0.1 4 ' + (document.getElementById('m0.0.0.0.0.1') !== null));
	});
</script>

<i id="m0.0.0.0.0.1"></i>
