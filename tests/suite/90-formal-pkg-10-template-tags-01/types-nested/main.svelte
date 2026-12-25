<script lang="ts">
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{#if yes}<p>{#snippet f<T>(x: T)}<b>{x}</b>{/snippet}{@render f(a)}</p>{/if}
