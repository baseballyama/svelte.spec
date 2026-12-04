<script>
	import { getContext } from 'svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	console.log('got 1.1.0 0 ' + String(getContext('c')));
	console.log('got 1.1.0 1 ' + String(getContext('a')));
</script>

<i id="m1.1.0"></i>
<C13 />
<C14 />
