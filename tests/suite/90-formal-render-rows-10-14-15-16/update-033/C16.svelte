<script>
	import { onMount, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.1.0.0.0 0');
	});
	console.log('init 0.1.0.0.0 1');
	setContext('a', 6);
	onMount(() => {
		console.log('run 0.1.0.0.0 3');
		return () => console.log('teardown 0.1.0.0.0 3 ' + (document.getElementById('m0.1.0.0.0') !== null));
	});
</script>

<i id="m0.1.0.0.0"></i>
