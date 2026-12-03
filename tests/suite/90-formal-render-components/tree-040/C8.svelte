<script>
	import { hasContext, onDestroy, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.0.1.1.0 0');
	});
	console.log('had 0.0.1.1.0 1 ' + hasContext('c'));
	setContext('a', 6);
	setContext('c', 5);
	setContext('c', 9);
	onDestroy(() => console.log('teardown 0.0.1.1.0 5 ' + (document.getElementById('m0.0.1.1.0') !== null)));
</script>

<i id="m0.0.1.1.0"></i>
