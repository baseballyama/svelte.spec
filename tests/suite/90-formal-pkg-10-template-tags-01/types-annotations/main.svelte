<script lang="ts">
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{#snippet f(x: string, y: { z: number } | null = null)}<b>{x}{y}</b>{/snippet}{@render f(a, b)}
