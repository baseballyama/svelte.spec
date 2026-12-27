<script>
	import { called, fail } from './lib.js';
	import P0_1 from './P0_1.svelte';
	import P0_2 from './P0_2.svelte';
	import P0_3 from './P0_3.svelte';
	import P0_4 from './P0_4.svelte';
	import P0_6 from './P0_6.svelte';
	import P0_7 from './P0_7.svelte';
	import P0_8 from './P0_8.svelte';
	import P0_9 from './P0_9.svelte';
</script>

<P0_1 /><svelte:boundary><P0_3 /><svelte:boundary><P0_4 /></svelte:boundary>{fail('a')}{#snippet failed(v161, v162)}<P0_2 {v161} {v162} />{v161}{/snippet}</svelte:boundary><div><svelte:boundary><P0_7 />{fail('b')}{#snippet failed(v163, v164)}<P0_6 {v163} {v164} />shown{/snippet}</svelte:boundary></div><svelte:boundary><P0_8 />{#snippet failed(v165, v166)}<i>no {v165} {called(v166)}</i>{/snippet}</svelte:boundary><svelte:boundary><P0_9 />{fail('c')}{#snippet failed(v167, v168)}<i>last {v167} {called(v168)}</i>{/snippet}</svelte:boundary>
