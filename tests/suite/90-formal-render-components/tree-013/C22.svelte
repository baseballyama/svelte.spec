<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 2.2.1.0.0 0');
	});
	setContext('a', 7);
	onDestroy(() => console.log('teardown 2.2.1.0.0 2 ' + (document.getElementById('m2.2.1.0.0') !== null)));
</script>

<i id="m2.2.1.0.0"></i>
