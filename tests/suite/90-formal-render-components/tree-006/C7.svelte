<script>
	import { getContext, onMount, setContext } from 'svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	setContext('c', 5);
	console.log('got 1.0 1 ' + String(getContext('a')));
	setContext('b', 6);
	onMount(() => {
		console.log('run 1.0 3');
		return () => console.log('teardown 1.0 3 ' + (document.getElementById('m1.0') !== null));
	});
</script>

<i id="m1.0"></i>
<C8>{#snippet sn3_0()}<C9 />{/snippet}{#snippet sn3_1()}<C10 />{/snippet}</C8>
