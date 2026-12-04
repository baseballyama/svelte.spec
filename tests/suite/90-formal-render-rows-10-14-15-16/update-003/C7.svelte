<script>
	import { getContext, onDestroy } from 'svelte';
	import C8 from './C8.svelte';
	import C11 from './C11.svelte';
	onDestroy(() => console.log('teardown 0.1 0 ' + (document.getElementById('m0.1') !== null)));
	console.log('got 0.1 1 ' + String(getContext('b')));
	console.log('got 0.1 2 ' + String(getContext('c')));
</script>

<i id="m0.1"></i>
<C8 />
<C11 />
