<script>
	import { setContext } from 'svelte';
	import C1 from './C1.svelte';
	import C9 from './C9.svelte';
	import C14 from './C14.svelte';
	import C19 from './C19.svelte';
	import C22 from './C22.svelte';
	$effect(() => {
		console.log('run r 0');
	});
	setContext('a', 5);
</script>

<i id="mr"></i>
<C1 />
<C9>{#snippet sn5_0()}<C14 />{/snippet}{#snippet sn5_1()}<C19 />{/snippet}</C9>
<C22 />
