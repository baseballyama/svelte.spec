<script>
	import { onMount, setContext } from 'svelte';
	setContext('c', 3);
	onMount(() => {
		console.log('run 0.1.2.0.0 1');
		return () => console.log('teardown 0.1.2.0.0 1 ' + (document.getElementById('m0.1.2.0.0') !== null));
	});
</script>

<i id="m0.1.2.0.0"></i>
