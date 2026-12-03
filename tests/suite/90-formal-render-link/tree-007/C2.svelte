<script>
	import { onMount, setContext } from 'svelte';
	setContext('c', 8);
	onMount(() => {
		console.log('run 1.0 1');
		return () => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null));
	});
</script>

<i id="m1.0"></i>
