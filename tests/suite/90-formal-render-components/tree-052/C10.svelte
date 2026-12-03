<script>
	import { getContext } from 'svelte';
	import C11 from './C11.svelte';
	console.log('got 1 0 ' + String(getContext('c')));
	console.log('got 1 1 ' + String(getContext('a')));
	console.log('got 1 2 ' + String(getContext('c')));
	console.log('got 1 3 ' + String(getContext('b')));
	console.log('got 1 4 ' + String(getContext('b')));
</script>

<i id="m1"></i>
<C11 />
