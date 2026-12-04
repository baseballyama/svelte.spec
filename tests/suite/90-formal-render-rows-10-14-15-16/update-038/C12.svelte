<script>
	import { onMount, setContext } from 'svelte';
	setContext('c', 6);
	onMount(() => {
		console.log('run 0.1.0.2.1.0 1');
	});
	setContext('a', 7);
	$effect(() => {
		console.log('run 0.1.0.2.1.0 3');
		return () => console.log('teardown 0.1.0.2.1.0 3 ' + (document.getElementById('m0.1.0.2.1.0') !== null));
	});
</script>

<i id="m0.1.0.2.1.0"></i>
