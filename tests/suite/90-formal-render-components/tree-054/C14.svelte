<script>
	import { getContext, setContext } from 'svelte';
	import C15 from './C15.svelte';
	setContext('b', 6);
	console.log('init 1.0 1');
	console.log('got 1.0 2 ' + String(getContext('b')));
</script>

<i id="m1.0"></i>
<C15 />
