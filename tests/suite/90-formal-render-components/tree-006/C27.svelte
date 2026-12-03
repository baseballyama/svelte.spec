<script>
	import { onMount, setContext } from 'svelte';
	setContext('b', 3);
	onMount(() => {
		console.log('run 2.1.0.0 1');
		return () => console.log('teardown 2.1.0.0 1 ' + (document.getElementById('m2.1.0.0') !== null));
	});
	onMount(() => {
		console.log('run 2.1.0.0 2');
		return () => console.log('teardown 2.1.0.0 2 ' + (document.getElementById('m2.1.0.0') !== null));
	});
</script>

<i id="m2.1.0.0"></i>
