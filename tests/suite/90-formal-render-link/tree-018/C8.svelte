<script>
	import { onMount, setContext } from 'svelte';
	setContext('a', 8);
	onMount(() => {
		console.log('run 1.0.0.2 1');
		return () => console.log('teardown 1.0.0.2 1 ' + (document.getElementById('m1.0.0.2') !== null));
	});
</script>

<i id="m1.0.0.2"></i>
