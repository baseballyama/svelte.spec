<script>
	import { onMount, setContext } from 'svelte';
	console.log('init 1.2.0.0 0');
	setContext('c', 3);
	console.log('init 1.2.0.0 2');
	onMount(() => {
		console.log('run 1.2.0.0 3');
		return () => console.log('teardown 1.2.0.0 3 ' + (document.getElementById('m1.2.0.0') !== null));
	});
</script>

<i id="m1.2.0.0"></i>
