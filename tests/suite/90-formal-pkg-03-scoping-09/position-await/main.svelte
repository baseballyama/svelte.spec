<script lang="ts">
	let n: number = 1;
	function act(...xs: any[]): any {}
</script>

{#await class { constructor(private x: number) {} } then y}{y}{/await}
