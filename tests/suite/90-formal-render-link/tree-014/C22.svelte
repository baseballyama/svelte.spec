<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 2.1.1.0 0 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 2.1.1.0 1 ' + (document.getElementById('m2.1.1.0') !== null)));
</script>

<i id="m2.1.1.0"></i>
