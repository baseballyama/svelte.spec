<script>
	import { called, fail, handler } from './lib.js';
	import P0_1 from './P0_1.svelte';
</script>

<svelte:boundary onerror={handler('h')}><b>gone</b>{fail('a')}gone{#snippet failed(v146, v147)}<i>own {v146} {called(v147)}</i>{/snippet}</svelte:boundary><p>between</p>{#snippet s1_0(v149, v150)}<i>attribute {v149} {called(v150)}</i>{/snippet}<svelte:boundary onerror={handler('h')} failed={s1_0}>gone<P0_1 /></svelte:boundary><div><svelte:boundary>{fail('d')}{#snippet failed(v151, v152)}<svelte:boundary>{fail('c')}{#snippet failed(v153, v154)}{v151}+{v153}{/snippet}</svelte:boundary>{called(v152)}{/snippet}</svelte:boundary></div>
