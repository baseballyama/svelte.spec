<script lang="ts">
	let n: number = 1;
	function act(...xs: any[]): any {}
</script>

{#each [class { @act m() {} }] as y (y)}{n}{/each}
