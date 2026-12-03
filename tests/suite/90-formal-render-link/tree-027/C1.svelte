<script>
	import { onMount, setContext } from 'svelte';
	console.log('init 0.0 0');
	setContext('a', 5);
	$effect.pre(() => {
		console.log('init 0.0 2');
	});
	setContext('c', 4);
	onMount(() => {
		console.log('run 0.0 4');
		return () => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0 5');
		return () => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
