<script>
	import { getContext, onDestroy } from 'svelte';
	import C7 from './C7.svelte';
	console.log('got 0.0.1 0 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 0.0.1 1 ' + (document.getElementById('m0.0.1') !== null)));
	console.log('got 0.0.1 2 ' + String(getContext('b')));
	console.log('got 0.0.1 3 ' + String(getContext('a')));
</script>

<i id="m0.0.1"></i>
<C7 />
