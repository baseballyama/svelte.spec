<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.0.1.1.0 0');
		return () => console.log('teardown 0.0.1.1.0 0 ' + (document.getElementById('m0.0.1.1.0') !== null));
	});
	setContext('b', 4);
	$effect(() => {
		console.log('run 0.0.1.1.0 2');
		return () => console.log('teardown 0.0.1.1.0 2 ' + (document.getElementById('m0.0.1.1.0') !== null));
	});
</script>

<i id="m0.0.1.1.0"></i>
