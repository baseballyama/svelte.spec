<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 2.0.0.1.0.2 0');
	});
	setContext('a', 2);
	onMount(() => {
		console.log('run 2.0.0.1.0.2 2');
		return () => console.log('teardown 2.0.0.1.0.2 2 ' + (document.getElementById('m2.0.0.1.0.2') !== null));
	});
</script>

<i id="m2.0.0.1.0.2"></i>
