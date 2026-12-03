<script>
	import { onMount, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.0.1.1.1 0');
	});
	setContext('c', 5);
	onMount(() => {
		console.log('run 2.0.1.1.1 2');
		return () => console.log('teardown 2.0.1.1.1 2 ' + (document.getElementById('m2.0.1.1.1') !== null));
	});
</script>

<i id="m2.0.1.1.1"></i>
