<script lang="ts">
	let items: any = [{ a: 1, b: 2 }, { a: 3, b: 4 }];
	let n = 5;
</script>

{#await 1 then v: number}{v}{/await}{#if true}{@const x: number = n}{@const [y]: [number, string?] = [1]}{x}{y}{/if}