<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.0 0');
	});
	console.log('init 0.0 1');
	setContext('c', 8);
	onMount(() => {
		console.log('run 0.0 3');
		return () => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
