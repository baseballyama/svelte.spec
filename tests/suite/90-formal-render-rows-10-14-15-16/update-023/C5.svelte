<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.1.0.0.0 0');
		return () => console.log('teardown 0.1.0.0.0 0 ' + (document.getElementById('m0.1.0.0.0') !== null));
	});
	setContext('c', 8);
	onMount(() => {
		console.log('run 0.1.0.0.0 2');
		return () => console.log('teardown 0.1.0.0.0 2 ' + (document.getElementById('m0.1.0.0.0') !== null));
	});
</script>

<i id="m0.1.0.0.0"></i>
