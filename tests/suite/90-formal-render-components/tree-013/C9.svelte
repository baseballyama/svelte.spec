<script>
	import { hasContext, onDestroy, onMount, setContext } from 'svelte';
	console.log('had 1.1.1.0 0 ' + hasContext('c'));
	setContext('c', 4);
	onDestroy(() => console.log('teardown 1.1.1.0 2 ' + (document.getElementById('m1.1.1.0') !== null)));
	onMount(() => {
		console.log('run 1.1.1.0 3');
	});
	onMount(() => {
		console.log('run 1.1.1.0 4');
		return () => console.log('teardown 1.1.1.0 4 ' + (document.getElementById('m1.1.1.0') !== null));
	});
</script>

<i id="m1.1.1.0"></i>
