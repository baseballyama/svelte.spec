<script>
	import { getAbortSignal, getAbortSignal as getAbortSignalInScript } from 'svelte';
	import { api, api as io } from './api.js';
	import P0_0 from './P0_0.svelte';

	let { x0, r, s } = $props();
	io.last(io.signal(s, getAbortSignalInScript()), 0);
	let x1 = await io.load(s, 0);
	let x2 = io.last(io.signal(s, getAbortSignalInScript()), 5);
	let x3 = await io.load(s, 1);
</script>

{api.last(api.signal(r, getAbortSignal()), 1)}<p title={api.last(api.signal(r, getAbortSignal()), 2)}>{api.last(api.signal(r, getAbortSignal()), 3)}</p>{#if x1}{api.last(api.signal(r, getAbortSignal()), 4)}{/if}<P0_0 x0={x3} {r} s={r} />{x2}
