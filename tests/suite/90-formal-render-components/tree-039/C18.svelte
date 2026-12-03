<script>
	import { onMount, setContext } from 'svelte';
	setContext('a', 5);
	onMount(() => {
		console.log('run 1.0.1.0.0 1');
	});
	setContext('b', 5);
	onMount(() => {
		console.log('run 1.0.1.0.0 3');
		return () => console.log('teardown 1.0.1.0.0 3 ' + (document.getElementById('m1.0.1.0.0') !== null));
	});
</script>

<i id="m1.0.1.0.0"></i>
