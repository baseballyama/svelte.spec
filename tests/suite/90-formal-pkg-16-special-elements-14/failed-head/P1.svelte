<script>
	import { called, promise } from './lib.js';
	import P1_1 from './P1_1.svelte';
	import P1_2 from './P1_2.svelte';
	import P1_3 from './P1_3.svelte';
	import P1_4 from './P1_4.svelte';
	import P1_6 from './P1_6.svelte';
	import P1_7 from './P1_7.svelte';
	import P1_8 from './P1_8.svelte';
	import P1_9 from './P1_9.svelte';
</script>

<P1_1 /><svelte:boundary><P1_3 /><svelte:boundary><P1_4 /></svelte:boundary>{await promise('a', false, 'a')}{#snippet failed(v171, v172)}<P1_2 {v171} {v172} />{v171}{/snippet}</svelte:boundary><div><svelte:boundary><P1_7 />{await promise('b', false, 'b')}{#snippet failed(v173, v174)}<P1_6 {v173} {v174} />shown{/snippet}</svelte:boundary></div><svelte:boundary><P1_8 />{#snippet failed(v175, v176)}<i>no {v175} {called(v176)}</i>{/snippet}</svelte:boundary><svelte:boundary><P1_9 />{await promise('c', false, 'c')}{#snippet failed(v177, v178)}<i>last {v177} {called(v178)}</i>{/snippet}</svelte:boundary>
