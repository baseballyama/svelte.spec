<script>
	import { onMount } from 'svelte';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	onMount(() => {
		console.log('run 0.0 0');
		return () => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
<C2 />
<C6>{#snippet sn2_0()}<C7 />{/snippet}{#snippet sn2_1()}<C8 />{/snippet}{#snippet sn2_2()}<C9 />{/snippet}</C6>
