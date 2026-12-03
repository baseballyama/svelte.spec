<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 2.1.0 0');
		return () => console.log('teardown 2.1.0 0 ' + (document.getElementById('m2.1.0') !== null));
	});
	console.log('init 2.1.0 1');
	$effect(() => {
		console.log('run 2.1.0 2');
	});
	setContext('a', 5);
</script>

<i id="m2.1.0"></i>
