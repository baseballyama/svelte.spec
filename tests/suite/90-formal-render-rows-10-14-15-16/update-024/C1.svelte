<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	setContext('b', 1);
	console.log('got 0.0 1 ' + String(getContext('c')));
	console.log('init 0.0 2');
	onDestroy(() => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null)));
</script>

<i id="m0.0"></i>
