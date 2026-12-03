<script>
	import { onMount, setContext } from 'svelte';
	setContext('a', 5);
	setContext('a', 8);
	onMount(() => {
		console.log('run 0.2.0.0.0.0 2');
		return () => console.log('teardown 0.2.0.0.0.0 2 ' + (document.getElementById('m0.2.0.0.0.0') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.2.0.0.0.0 3');
	});
</script>

<i id="m0.2.0.0.0.0"></i>
