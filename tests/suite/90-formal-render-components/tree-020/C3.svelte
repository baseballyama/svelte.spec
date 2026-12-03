<script>
	import { onMount, setContext } from 'svelte';
	setContext('a', 4);
	onMount(() => {
		console.log('run 0.0.0.0.0.0 1');
	});
	onMount(() => {
		console.log('run 0.0.0.0.0.0 2');
		return () => console.log('teardown 0.0.0.0.0.0 2 ' + (document.getElementById('m0.0.0.0.0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.0.0.0.0 3');
		return () => console.log('teardown 0.0.0.0.0.0 3 ' + (document.getElementById('m0.0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0.0"></i>
