<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	setContext('a', 3);
	onDestroy(() => console.log('teardown 2.0.1 1 ' + (document.getElementById('m2.0.1') !== null)));
	console.log('got 2.0.1 2 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 2.0.1 3');
	});
	$effect.pre(() => {
		console.log('init 2.0.1 4');
	});
</script>

<i id="m2.0.1"></i>
<C28 />
<C29 />
