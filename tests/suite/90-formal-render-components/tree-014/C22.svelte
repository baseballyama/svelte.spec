<script>
	import { getContext } from 'svelte';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	console.log('got 1.1 0 ' + String(getContext('a')));
	console.log('got 1.1 1 ' + String(getContext('b')));
	console.log('got 1.1 2 ' + String(getContext('b')));
</script>

<i id="m1.1"></i>
<C23 />
<C24 />
