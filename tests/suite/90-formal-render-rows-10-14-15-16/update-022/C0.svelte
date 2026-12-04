<script>
	import { onMount } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	onMount(() => {
		console.log('run r 0');
	});
</script>

<i id="mr"></i>
<C1>{#snippet sn0_0()}<C2 />{/snippet}{#snippet sn0_1()}<C4 />{/snippet}</C1>
