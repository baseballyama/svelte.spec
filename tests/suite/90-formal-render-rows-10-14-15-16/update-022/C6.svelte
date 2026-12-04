<script>
	import { onMount, setContext } from 'svelte';
	setContext('a', 5);
	onMount(() => {
		console.log('run 0.0.1.0.1 1');
		return () => console.log('teardown 0.0.1.0.1 1 ' + (document.getElementById('m0.0.1.0.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.0.1.0.1 2');
	});
</script>

<i id="m0.0.1.0.1"></i>
