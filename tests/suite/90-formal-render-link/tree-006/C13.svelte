<script>
	import { hasContext, onDestroy, onMount, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.2.1 0');
		return () => console.log('teardown 0.2.1 0 ' + (document.getElementById('m0.2.1') !== null));
	});
	setContext('b', 6);
	console.log('had 0.2.1 2 ' + hasContext('a'));
	onDestroy(() => console.log('teardown 0.2.1 3 ' + (document.getElementById('m0.2.1') !== null)));
	onMount(() => {
		console.log('run 0.2.1 4');
	});
</script>

<i id="m0.2.1"></i>
