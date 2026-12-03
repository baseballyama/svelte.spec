<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 0.1 0 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 0.1 1 ' + (document.getElementById('m0.1') !== null)));
</script>

<i id="m0.1"></i>
