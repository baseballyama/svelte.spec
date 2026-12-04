<script>
	import { getContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 2.0.1.0.0 0 ' + (document.getElementById('m2.0.1.0.0') !== null)));
	console.log('got 2.0.1.0.0 1 ' + String(getContext('b')));
</script>

<i id="m2.0.1.0.0"></i>
