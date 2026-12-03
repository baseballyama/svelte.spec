<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.0 0');
	});
	onDestroy(() => console.log('teardown 0.0 1 ' + (document.getElementById('m0.0') !== null)));
	setContext('a', 2);
</script>

<i id="m0.0"></i>
