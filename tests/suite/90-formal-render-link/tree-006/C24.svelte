<script>
	import { setContext } from 'svelte';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	setContext('c', 4);
	console.log('init 1.2.1 1');
</script>

<i id="m1.2.1"></i>
<C25 />
<C26 />
