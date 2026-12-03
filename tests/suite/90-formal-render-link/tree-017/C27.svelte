<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 2.2.0.0.0.0 0');
		return () => console.log('teardown 2.2.0.0.0.0 0 ' + (document.getElementById('m2.2.0.0.0.0') !== null));
	});
	onMount(() => {
		console.log('run 2.2.0.0.0.0 1');
		return () => console.log('teardown 2.2.0.0.0.0 1 ' + (document.getElementById('m2.2.0.0.0.0') !== null));
	});
	setContext('a', 3);
	$effect(() => {
		console.log('run 2.2.0.0.0.0 3');
		return () => console.log('teardown 2.2.0.0.0.0 3 ' + (document.getElementById('m2.2.0.0.0.0') !== null));
	});
</script>

<i id="m2.2.0.0.0.0"></i>
