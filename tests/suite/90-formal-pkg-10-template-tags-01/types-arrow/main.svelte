<script lang="ts">
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{#snippet f <T extends (v: string) => void> (x: string, { p, q }: { p: string, q: Array<string> }, g: T | null = null)}<b>{x}{p}</b>{/snippet}{@render f(a, o)}
