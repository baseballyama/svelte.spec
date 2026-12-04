<script>
	import { onMount, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.1.0 0');
	});
	$effect(() => {
		console.log('run 0.0.1.0 1');
		return () => console.log('teardown 0.0.1.0 1 ' + (document.getElementById('m0.0.1.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.1.0 2');
		return () => console.log('teardown 0.0.1.0 2 ' + (document.getElementById('m0.0.1.0') !== null));
	});
	setContext('c', 7);
	$effect.pre(() => {
		console.log('init 0.0.1.0 4');
	});
</script>

<i id="m0.0.1.0"></i>
