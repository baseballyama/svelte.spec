<script>
	import { onMount, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.1.0.1.1 0');
	});
	setContext('c', 8);
	setContext('c', 6);
	onMount(() => {
		console.log('run 0.1.0.1.1 3');
	});
	onMount(() => {
		console.log('run 0.1.0.1.1 4');
		return () => console.log('teardown 0.1.0.1.1 4 ' + (document.getElementById('m0.1.0.1.1') !== null));
	});
</script>

<i id="m0.1.0.1.1"></i>
