<script>
	import { hasContext, onDestroy, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.2.1.0 0');
	});
	setContext('c', 7);
	console.log('had 0.2.1.0 2 ' + hasContext('c'));
	onMount(() => {
		console.log('run 0.2.1.0 3');
	});
	onDestroy(() => console.log('teardown 0.2.1.0 4 ' + (document.getElementById('m0.2.1.0') !== null)));
</script>

<i id="m0.2.1.0"></i>
