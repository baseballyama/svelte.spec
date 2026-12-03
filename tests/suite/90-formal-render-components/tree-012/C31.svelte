<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 2 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 2 1');
		return () => console.log('teardown 2 1 ' + (document.getElementById('m2') !== null));
	});
</script>

<i id="m2"></i>
