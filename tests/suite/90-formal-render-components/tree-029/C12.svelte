<script>
	import { setContext } from 'svelte';
	import C13 from './C13.svelte';
	setContext('a', 7);
	console.log('init 1.1.1.0 1');
</script>

<i id="m1.1.1.0"></i>
<C13 />
