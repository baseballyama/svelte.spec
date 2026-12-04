<script>
	import { onMount, setContext } from 'svelte';
	setContext('b', 2);
	setContext('b', 5);
	onMount(() => {
		console.log('run 1.1.0.0 2');
		return () => console.log('teardown 1.1.0.0 2 ' + (document.getElementById('m1.1.0.0') !== null));
	});
	onMount(() => {
		console.log('run 1.1.0.0 3');
	});
</script>

<i id="m1.1.0.0"></i>
