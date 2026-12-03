<script>
	import { getContext, setContext } from 'svelte';
	import C22 from './C22.svelte';
	import C23 from './C23.svelte';
	$effect(() => {
		console.log('run 2.1.1 0');
	});
	setContext('c', 6);
	console.log('got 2.1.1 2 ' + String(getContext('b')));
</script>

<i id="m2.1.1"></i>
<C22 />
<C23 />
