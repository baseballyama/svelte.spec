<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.1.0.1.0 0');
		return () => console.log('teardown 0.1.0.1.0 0 ' + (document.getElementById('m0.1.0.1.0') !== null));
	});
	setContext('b', 3);
	$effect.pre(() => {
		console.log('init 0.1.0.1.0 2');
	});
	$effect(() => {
		console.log('run 0.1.0.1.0 3');
		return () => console.log('teardown 0.1.0.1.0 3 ' + (document.getElementById('m0.1.0.1.0') !== null));
	});
</script>

<i id="m0.1.0.1.0"></i>
