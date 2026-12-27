<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	let { v } = $props();
</script>x{v} {v}<A {v} /><B {v} /><C {v} />