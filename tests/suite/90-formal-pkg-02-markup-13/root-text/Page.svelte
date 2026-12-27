<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let { on, v } = $props();
</script><A {on} {v} /><B {on} {v} />