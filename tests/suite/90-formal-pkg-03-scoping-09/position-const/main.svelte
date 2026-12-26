<script lang="ts">
	let n: number = 1;
	function act(...xs: any[]): any {}
</script>

{#if n}{@const y = class { @act m() {} }}{y}{/if}
