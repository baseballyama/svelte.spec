<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.1.0 0');
		return () => console.log('teardown 1.1.0 0 ' + (document.getElementById('m1.1.0') !== null));
	});
	setContext('c', 1);
	setContext('c', 7);
	$effect.pre(() => {
		console.log('init 1.1.0 3');
	});
</script>

<i id="m1.1.0"></i>
