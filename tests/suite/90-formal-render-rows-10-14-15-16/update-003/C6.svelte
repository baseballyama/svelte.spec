<script>
	import { getContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 0.0.0.0.1 0 ' + (document.getElementById('m0.0.0.0.1') !== null)));
	console.log('got 0.0.0.0.1 1 ' + String(getContext('a')));
</script>

<i id="m0.0.0.0.1"></i>
