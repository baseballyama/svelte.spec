<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 1.1.0.0.1.1 0 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 1.1.0.0.1.1 1 ' + (document.getElementById('m1.1.0.0.1.1') !== null)));
</script>

<i id="m1.1.0.0.1.1"></i>
