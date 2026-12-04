<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	console.log('init 2.1 0');
	setContext('c', 9);
	onMount(() => {
		console.log('run 2.1 2');
	});
	onDestroy(() => console.log('teardown 2.1 3 ' + (document.getElementById('m2.1') !== null)));
</script>

<i id="m2.1"></i>
