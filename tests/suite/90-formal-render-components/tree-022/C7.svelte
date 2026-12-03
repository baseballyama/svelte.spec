<script>
	import { hasContext, onDestroy, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.0.0 0');
	});
	console.log('had 1.0.0 1 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 1.0.0 2 ' + (document.getElementById('m1.0.0') !== null)));
	setContext('b', 4);
</script>

<i id="m1.0.0"></i>
