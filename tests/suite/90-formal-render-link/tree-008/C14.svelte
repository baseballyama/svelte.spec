<script>
	import { hasContext, onMount, setContext } from 'svelte';
	console.log('had 1.0.0.1.1 0 ' + hasContext('b'));
	setContext('c', 1);
	$effect(() => {
		console.log('run 1.0.0.1.1 2');
		return () => console.log('teardown 1.0.0.1.1 2 ' + (document.getElementById('m1.0.0.1.1') !== null));
	});
	onMount(() => {
		console.log('run 1.0.0.1.1 3');
	});
</script>

<i id="m1.0.0.1.1"></i>
