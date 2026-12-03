<script>
	import { setContext } from 'svelte';
	import C6 from './C6.svelte';
	setContext('a', 9);
	$effect.pre(() => {
		console.log('init 1 1');
	});
</script>

<i id="m1"></i>
<C6 />
