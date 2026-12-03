<script>
	import { onMount, setContext } from 'svelte';
	setContext('c', 3);
	onMount(() => {
		console.log('run 0.0.0.0.1.0 1');
		return () => console.log('teardown 0.0.0.0.1.0 1 ' + (document.getElementById('m0.0.0.0.1.0') !== null));
	});
	setContext('b', 5);
	onMount(() => {
		console.log('run 0.0.0.0.1.0 3');
		return () => console.log('teardown 0.0.0.0.1.0 3 ' + (document.getElementById('m0.0.0.0.1.0') !== null));
	});
</script>

<i id="m0.0.0.0.1.0"></i>
