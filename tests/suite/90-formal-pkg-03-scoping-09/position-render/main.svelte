<script lang="ts">
	let n: number = 1;
	function act(...xs: any[]): any {}
</script>

{#snippet s(a: any)}{a}{/snippet}
{@render s((() => { enum E { A } return 'x'; })())}
