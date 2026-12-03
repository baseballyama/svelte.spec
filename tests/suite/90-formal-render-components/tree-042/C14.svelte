<script>
	import { onMount, setContext } from 'svelte';
	setContext('a', 5);
	onMount(() => {
		console.log('run 0.1.0.1 1');
		return () => console.log('teardown 0.1.0.1 1 ' + (document.getElementById('m0.1.0.1') !== null));
	});
</script>

<i id="m0.1.0.1"></i>
