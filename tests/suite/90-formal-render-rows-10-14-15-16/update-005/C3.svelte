<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0.0 0');
	});
	onDestroy(() => console.log('teardown 0.0.0.0 1 ' + (document.getElementById('m0.0.0.0') !== null)));
	setContext('c', 8);
	$effect.pre(() => {
		console.log('init 0.0.0.0 3');
	});
	console.log('init 0.0.0.0 4');
</script>

<i id="m0.0.0.0"></i>
