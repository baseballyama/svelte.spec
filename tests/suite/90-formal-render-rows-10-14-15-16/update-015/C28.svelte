<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 1.0.2 0 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 1.0.2 1 ' + (document.getElementById('m1.0.2') !== null)));
</script>

<i id="m1.0.2"></i>
