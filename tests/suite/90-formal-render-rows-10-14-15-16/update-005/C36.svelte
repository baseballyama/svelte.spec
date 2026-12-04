<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('init 2.2.1.1 0');
	console.log('got 2.2.1.1 1 ' + String(getContext('a')));
	console.log('init 2.2.1.1 2');
	onDestroy(() => console.log('teardown 2.2.1.1 3 ' + (document.getElementById('m2.2.1.1') !== null)));
</script>

<i id="m2.2.1.1"></i>
