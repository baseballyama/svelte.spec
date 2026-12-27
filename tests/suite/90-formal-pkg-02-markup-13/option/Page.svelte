<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let { on, v } = $props();
</script>{#if on}<g></g>{/if}x{v} {v}{#if on}{v} {v}{/if}<A {v} /><B {v} /><C {v} />