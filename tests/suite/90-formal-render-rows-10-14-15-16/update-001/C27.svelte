<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 2.1.0.0.1 0');
		return () => console.log('teardown 2.1.0.0.1 0 ' + (document.getElementById('m2.1.0.0.1') !== null));
	});
	setContext('a', 3);
	setContext('b', 1);
	onMount(() => {
		console.log('run 2.1.0.0.1 3');
		return () => console.log('teardown 2.1.0.0.1 3 ' + (document.getElementById('m2.1.0.0.1') !== null));
	});
</script>

<i id="m2.1.0.0.1"></i>
