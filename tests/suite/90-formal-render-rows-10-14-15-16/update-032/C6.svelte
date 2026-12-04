<script>
	import { getContext, setContext } from 'svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	setContext('a', 8);
	console.log('got 0.0.1 1 ' + String(getContext('c')));
	console.log('got 0.0.1 2 ' + String(getContext('b')));
	console.log('got 0.0.1 3 ' + String(getContext('a')));
</script>

<i id="m0.0.1"></i>
<C7 />
<C8 />
