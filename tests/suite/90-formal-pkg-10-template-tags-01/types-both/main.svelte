<script lang="ts">
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{#snippet f<T extends string, U = Array<T>>(x: T, y: U)}<b>{x}{y}</b>{/snippet}{@render f(a, b)}
