<script>
	import { onMount } from 'svelte';
	onMount(() => {
		console.log('run 1.1.1.1 0');
		return () => console.log('teardown 1.1.1.1 0 ' + (document.getElementById('m1.1.1.1') !== null));
	});
	console.log('init 1.1.1.1 1');
</script>

<i id="m1.1.1.1"></i>
