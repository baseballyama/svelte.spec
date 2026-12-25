<script lang="ts">
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{#snippet f(x: string, y ?: string)}<b>{x}{y ?? 'none'}</b>{/snippet}{@render f(a)}
