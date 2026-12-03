<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	setContext('a', 5);
	onDestroy(() => console.log('teardown 2.0.0.1.1.1 1 ' + (document.getElementById('m2.0.0.1.1.1') !== null)));
	onMount(() => {
		console.log('run 2.0.0.1.1.1 2');
		return () => console.log('teardown 2.0.0.1.1.1 2 ' + (document.getElementById('m2.0.0.1.1.1') !== null));
	});
</script>

<i id="m2.0.0.1.1.1"></i>
