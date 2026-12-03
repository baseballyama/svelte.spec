<script>
	import { onMount, setContext } from 'svelte';
	setContext('c', 2);
	onMount(() => {
		console.log('run 1.2.0.2.0.2 1');
		return () => console.log('teardown 1.2.0.2.0.2 1 ' + (document.getElementById('m1.2.0.2.0.2') !== null));
	});
</script>

<i id="m1.2.0.2.0.2"></i>
