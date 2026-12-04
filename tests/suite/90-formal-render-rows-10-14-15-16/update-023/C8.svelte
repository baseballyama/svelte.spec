<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	console.log('got 1.1 0 ' + String(getContext('c')));
	console.log('init 1.1 1');
	onDestroy(() => console.log('teardown 1.1 2 ' + (document.getElementById('m1.1') !== null)));
	setContext('c', 9);
</script>

<i id="m1.1"></i>
