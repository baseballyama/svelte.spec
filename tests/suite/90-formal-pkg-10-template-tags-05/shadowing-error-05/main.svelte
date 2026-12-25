<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = $state(1);
</script>

<o.C y>{#snippet q()}q{/snippet}{#snippet y()}q{/snippet}</o.C>
