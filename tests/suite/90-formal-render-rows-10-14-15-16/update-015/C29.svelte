<script>
	import { getContext } from 'svelte';
	import C30 from './C30.svelte';
	import C31 from './C31.svelte';
	console.log('got 1.1.0 0 ' + String(getContext('c')));
	console.log('init 1.1.0 1');
	$effect.pre(() => {
		console.log('init 1.1.0 2');
	});
	console.log('got 1.1.0 3 ' + String(getContext('a')));
</script>

<i id="m1.1.0"></i>
<C30 />
<C31 />
