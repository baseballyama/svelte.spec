<script>
	import { onMount, setContext } from 'svelte';
	setContext('b', 2);
	onMount(() => {
		console.log('run 1.0.0.1.1 1');
	});
	setContext('a', 3);
	onMount(() => {
		console.log('run 1.0.0.1.1 3');
		return () => console.log('teardown 1.0.0.1.1 3 ' + (document.getElementById('m1.0.0.1.1') !== null));
	});
</script>

<i id="m1.0.0.1.1"></i>
