<script lang="ts">
	let n: number = 1;
	function act(...xs: any[]): any {}
</script>

{#snippet s(a: any = class { constructor(private x: number) {} })}{a}{/snippet}
{@render s()}
