<script>
	import { getContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 0.1 0 ' + (document.getElementById('m0.1') !== null)));
	console.log('got 0.1 1 ' + String(getContext('b')));
</script>

<i id="m0.1"></i>
