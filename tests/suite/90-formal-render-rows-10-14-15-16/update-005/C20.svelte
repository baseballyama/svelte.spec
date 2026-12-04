<script>
	import { onMount, setContext } from 'svelte';
	console.log('init 2.1.0.0.0 0');
	setContext('b', 6);
	console.log('init 2.1.0.0.0 2');
	setContext('b', 4);
	onMount(() => {
		console.log('run 2.1.0.0.0 4');
		return () => console.log('teardown 2.1.0.0.0 4 ' + (document.getElementById('m2.1.0.0.0') !== null));
	});
</script>

<i id="m2.1.0.0.0"></i>
